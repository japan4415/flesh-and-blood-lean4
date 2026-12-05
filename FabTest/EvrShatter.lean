module

import FabCards.EVR
import FabCards.MPG
import Fab.Rules.Setup
import FabTest.CruSimulationFixtures
meta import FabCards.EVR
meta import FabCards.MPG
meta import Fab.Rules.Setup
meta import FabTest.CruSimulationFixtures

namespace FabTest.EvrShatter

open Fab FabCards FabTest.CruSimulationFixtures

private def shatter := EVR.EVR_054_Y
private def weapon := { WTR.WTR_115 with front := { WTR.WTR_115.front with power := some 5 } }
private def equipment (name : String) (position : Subtype) (defense : Int) : CardDef := {
  id := ⟨name⟩, front := { name, types := [.equipment], subtypes := [position], defense := some defense } }
private def low := equipment "Low defense armor" .head 1
private def equal := equipment "Equal defense armor" .chest 2

private def setup (seats : List PlayerId := [payer, opponent]) (palace : Bool := false) : GameState :=
  let config : GameConfig := if seats.length == 2 && !palace then .ccDuel else
    { format := .upf, mode := .upf seats.length, smashPalace := palace }
  let state : GameState := {
    config, cards := ⟨[weapon, shatter, low, equal, MPG.SMP_021]⟩, active := some payer,
    turn := 4, phase := .actionPhase, turnOrder := seats, pending := [.priority payer 0] }
  seats.foldl (fun state player => state.setLife player 20)
    (state.setPool payer { actionPoints := 1, resources := 1 })

private def own (kind : ActionKind) : Action := ⟨.player payer, kind⟩

private def result (replace : Bool) : Option Bool := do
  let (s, source) ← placeCard setup payer .weapon weapon
  let (s, reaction) ← placeInHand s payer shatter
  let (s, lowArmor) ← placeCard s opponent .head low
  let (s, equalArmor) ← placeCard s opponent .chest equal
  let defending ← runActions s (own (.attackWeapon source) :: passBoth ++ passBoth)
  let reactionStep ← runActions defending ([⟨.player opponent, .defendCard lowArmor⟩,
    ⟨.player opponent, .defendCard equalArmor⟩, ⟨.player opponent, .defendDone⟩] ++ passBoth)
  let modified ← runActions reactionStep ([own (.playCard reaction), own (.pickWeaponTarget source)] ++ passBoth)
  let offered ← runActions modified passBoth
  let actions := legalActions offered
  let selected := if replace then some lowArmor.n else none
  let done ← runActions offered [own (.pickReplacement selected)]
  let link ← done.combat.bind CombatChain.activeLink?
  return shatter.wfBool && actions.contains (own (.pickReplacement (some lowArmor.n))) &&
    !actions.contains (own (.pickReplacement (some equalArmor.n))) &&
    (done.zone (.player opponent .graveyard)).any
      (fun id => (done.cardDefOf? id).any (·.id == low.id)) == replace &&
    done.lifeOf opponent == (if replace then 20 else 18) && link.hit == !replace &&
    done.destroyedCardsByPlayerThisTurn.any (fun (player, face) => player == payer && face.name == low.front.name) == replace &&
    !done.destroyedCardsByPlayerThisTurn.any (fun (player, face) => player == opponent && face.name == low.front.name)

private def replacementChoice (selection : Option Nat) : Action := own (.pickReplacement selection)

private def activateCrushingImpact (s : GameState) : Option GameState := do
  let eventDeck ← addPalaceEvents { s with phase := .startPhase } (s.nextId + 100) [MPG.SMP_021.id]
  let (opened, _) ← (advance 64 { eventDeck with pending := [.actionPhaseStart payer] } []).toOption
  runActions opened passBoth

private def shatterAndCrushingImpact (crushingFirst : Bool) : Option Bool := do
  let (s, source) ← placeCard (setup (palace := true)) payer .weapon weapon
  let (s, reaction) ← placeInHand s payer shatter
  let (s, lowArmor) ← placeCard s opponent .head low
  let (s, equalArmor) ← placeCard s opponent .chest equal
  let ready ← activateCrushingImpact s
  let crushing ← ready.activeReplacements.find? (·.action == .raiseSmallDamage 4)
  let defending ← runActions ready (own (.attackWeapon source) :: passBoth ++ passBoth)
  let reacting ← runActions defending ([⟨.player opponent, .defendCard lowArmor⟩,
    ⟨.player opponent, .defendCard equalArmor⟩, ⟨.player opponent, .defendDone⟩] ++ passBoth)
  let modified ← runActions reacting ([own (.playCard reaction), own (.pickWeaponTarget source)] ++ passBoth)
  let offered ← runActions modified passBoth
  let replacing ← offered.activeEffects.find? (·.op == .weaponDamageMayShatter)
  let choices := legalActions offered
  let first := if crushingFirst then crushing.id else replacing.id
  let selecting ← runActions offered [replacementChoice (some first)]
  let armor := if crushingFirst then equalArmor else lowArmor
  let destroyed ← runActions selecting [replacementChoice (some armor.n)]
  let link ← destroyed.combat.bind CombatChain.activeLink?
  return choices.contains (replacementChoice (some crushing.id)) &&
    choices.contains (replacementChoice (some replacing.id)) && !choices.contains (replacementChoice none) &&
    (legalActions selecting).contains (replacementChoice (some equalArmor.n)) == crushingFirst &&
    destroyed.activeReplacements.any (·.id == crushing.id) == !crushingFirst &&
    destroyed.lifeOf opponent == 20 && !link.hit &&
    (destroyed.zone (.player opponent .graveyard)).any (fun id =>
      (destroyed.cardDefOf? id).any (·.id == (if crushingFirst then equal.id else low.id)))

private def twoDefenseGroups (replaceFirst : Bool) : Option Bool := do
  let third : PlayerId := ⟨2⟩
  let seats := [payer, opponent, third]
  let passes := seats.map fun p => Action.mk (.player p) .pass
  let (s, source) ← placeCard (setup seats) payer .weapon weapon
  let (s, reaction) ← placeInHand s payer shatter
  let (s, firstLow) ← placeCard s opponent .head low
  let (s, firstEqual) ← placeCard s opponent .chest equal
  let (s, secondLow) ← placeCard s third .head low
  let (s, secondEqual) ← placeCard s third .chest equal
  let declared ← runActions s [own (.attackWeapon source), own (.pickHeroTarget opponent)]
  let layer ← (declared.zone .stack).head?
  let info ← declared.layerMeta.get? layer.n
  -- Exercise one weapon attack with two target groups through the normal combat windows.
  let metadata := declared.layerMeta.insert layer.n { info with additionalAttackRecipients := [.hero third] }
  let grouped := { declared with layerMeta := metadata }
  let defending ← runActions grouped (passes ++ passes)
  let reacting ← runActions defending ([⟨.player opponent, .defendCard firstLow⟩,
    ⟨.player opponent, .defendCard firstEqual⟩, ⟨.player opponent, .defendDone⟩,
    ⟨.player third, .defendCard secondLow⟩, ⟨.player third, .defendCard secondEqual⟩,
    ⟨.player third, .defendDone⟩] ++ passes)
  let modified ← runActions reacting ([own (.playCard reaction), own (.pickWeaponTarget source)] ++ passes)
  let first ← runActions modified passes
  let firstChoice := if replaceFirst then some firstLow.n else none
  let second ← runActions first [replacementChoice firstChoice]
  let finished ← runActions second [replacementChoice (some secondLow.n)]
  let link ← finished.combat.bind CombatChain.activeLink?
  let firstDamage := if replaceFirst then 0 else 2
  return link.targetDamage == [(.hero opponent, firstDamage), (.hero third, 0)] &&
    finished.lifeOf opponent == 20 - Int.ofNat firstDamage && finished.lifeOf third == 20 &&
    (legalActions first).contains (replacementChoice (some firstLow.n)) &&
    !(legalActions first).contains (replacementChoice (some secondLow.n)) &&
    (legalActions second).contains (replacementChoice (some secondLow.n)) &&
    !(legalActions second).contains (replacementChoice (some firstLow.n)) &&
    (finished.zone (.player opponent .graveyard)).any (fun id => (finished.cardDefOf? id).any (·.id == low.id)) == replaceFirst &&
    (finished.zone (.player third .graveyard)).any (fun id => (finished.cardDefOf? id).any (·.id == low.id))

private def usesWeaponController : Option Bool := do
  let (s, source) ← placeCard setup opponent .weapon weapon
  let grant : ContinuousEffect := {
    id := s.nextTimestamp, source, controller := payer, target := .weaponAttacks source,
    op := .weaponDamageMayShatter, duration := .thisTurn, timestamp := ⟨s.nextTimestamp⟩ }
  let replacements := weaponDamageReplacements { s with activeEffects := [grant] } (some (opponent, source))
  return replacements.map (·.controller) == [opponent]

#guard result true == some true
#guard result false == some true
#guard shatterAndCrushingImpact true == some true
#guard shatterAndCrushingImpact false == some true
#guard twoDefenseGroups true == some true
#guard twoDefenseGroups false == some true
#guard usesWeaponController == some true

end FabTest.EvrShatter

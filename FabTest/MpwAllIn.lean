module

import FabCards.MPW
import FabCards.HVY
import FabTest.CruSimulationFixtures
meta import FabCards.MPW
meta import FabCards.HVY
meta import FabTest.CruSimulationFixtures

namespace FabTest.MpwAllIn

open Fab FabCards FabTest.CruSimulationFixtures

private def stake := MPW.MPW_027_R
private def gold := DYN.DYN_243
private def aegis := HVY.HVY_051
private def weapon (subtype : Subtype) : CardDef := {
  id := ⟨if subtype == .sword then "All In Sword" else "All In Axe"⟩, front := {
    name := "Fixture Weapon", types := [.weapon], subtypes := [subtype, .oneHanded],
    power := some 3, abilities := [WTR.weaponAttackAbility 0] } }
private def block : CardDef := {
  id := ⟨"All In Block"⟩, front := { name := "Fixture Block", types := [.block], defense := some 8 } }
private def spectra : CardDef := {
  id := ⟨"All In Spectra"⟩, front := {
    name := "Fixture Spectra", types := [.action], subtypes := [.aura], keywords := [.spectra] } }
private def board : GameState :=
  let s : GameState := {
    config := .ccDuel, cards := ⟨[stake, gold, aegis, weapon .sword, weapon .axe, block, spectra]⟩
    active := some payer, turn := 4, phase := .actionPhase, turnOrder := [payer, opponent],
    pending := [.priority payer 0] }
  ((s.setLife payer 30).setLife opponent 30).setPool payer { actionPoints := 3 }

private def act (a : ActionKind) : Action := ⟨.player payer, a⟩
private def defend (a : ActionKind) : Action := ⟨.player opponent, a⟩
private def prepared : Option GameState := do
  let (s, card) ← placeInHand board payer stake
  runActions s (act (.playCard card) :: passBoth)

private def attackOutcome (miss : Bool) : Option Bool := do
  let s ← prepared
  let (s, blade) ← placeCard s payer .weapon (weapon .sword)
  let (s, shield) ← placeCard s payer .weapon aegis
  let (s, own) ← addObject s (.player payer .permanent) (enteringToken s payer gold.id false) .top
  let (s, enemy) ← addObject s (.player opponent .permanent) (enteringToken s opponent gold.id false) .top
  let (s, guardCard) ← placeInHand s opponent block
  let entered ← runActions s (act (.attackWeapon blade) :: passBoth)
  let rewarded ← resolveSingleTrigger entered
  let link ← rewarded.combat.bind CombatChain.activeLink?
  let lateTriggers := rewarded.delayedTriggers.filter (·.watch == .combatLinkResolves link.linkId)
  let ready ← runActions rewarded passBoth
  let defended ← runActions ready
    ((if miss then [defend (.defendCard guardCard)] else []) ++ [defend .defendDone] ++ passBoth ++ passBoth ++ passBoth)
  let finished ← resolveSingleTrigger defended
  return stake.wfBool && rewarded.locate own == none && rewarded.locate shield == none &&
    rewarded.locate enemy == some (.player opponent .permanent) &&
    linkAttackPower rewarded link == 7 && lateTriggers.length == 1 &&
    finished.lifeOf payer == (if miss then 0 else 30) &&
    finished.lifeOf opponent == (if miss then 30 else 23) &&
    finished.result.isSome == miss

private def unaffected (useSpectra : Bool) : Option Bool := do
  let s ← prepared
  let (s, blade) ← placeCard s payer .weapon (weapon (if useSpectra then .sword else .axe))
  let (s, aura) ← if useSpectra then placeCard s opponent .permanent spectra else some (s, ⟨999⟩)
  let next ← runActions s ([act (.attackWeapon blade)] ++
    (if useSpectra then [act (.pickObjectTarget aura)] else []) ++
    (if useSpectra then [] else passBoth))
  let settled ← if useSpectra then resolveSingleTrigger next else some next
  return settled.delayedTriggers.any (fun trigger =>
    match trigger.watch with | .weaponAttackThisTurn _ _ true => true | _ => false) &&
    settled.pendingTriggers.isEmpty && (if useSpectra then settled.combat.isNone else true)

#guard attackOutcome true == some true
#guard attackOutcome false == some true
#guard unaffected false == some true
#guard unaffected true == some true

end FabTest.MpwAllIn

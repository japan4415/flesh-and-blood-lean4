module

import FabCards.ELE
import FabCards.SEA
import FabCards.SUP
import FabTest.CruSimulationFixtures
meta import FabCards.ELE
meta import FabCards.SEA
meta import FabCards.SUP
meta import FabTest.CruSimulationFixtures

namespace FabTest.TalentFightsAndPirateLoot

open Fab FabCards FabTest.CruSimulationFixtures

private def filler (name : String) (tag : Option Talent := none) : CardDef :=
  { id := ⟨name⟩
    front := { name, types := [.action], defense := some 0, supertypes := tag.toList.map .talent } }

private def hero (tag : Option Talent) : CardDef :=
  { id := ⟨"Talent fights hero"⟩
    front := { name := "Talent fights hero", types := [.hero], life := some 40, supertypes := tag.toList.map .talent } }

private def crew (pirate : Bool) : CardDef :=
  { id := ⟨"Pirate loot attacking ally"⟩
    front := {
      name := "Pirate loot attacking ally", types := [.action], subtypes := [.ally], life := some 4, power := some 2
      supertypes := if pirate then [.class_ .pirate] else [.generic]
      abilities := [.activated .action true { actionPoints := 1 } [] none false { body := .prim .allyAttack }] } }

private def board (cards : List CardDef) : GameState :=
  let s : GameState := {
    config := .ccDuel, cards := ⟨cards⟩, active := some payer, turn := 4
    phase := .actionPhase, turnOrder := [payer, opponent], pending := [.priority payer 0] }
  ((s.setLife payer 40).setLife opponent 40).setPool payer { resources := 8, actionPoints := 3 }

private def act (kind : ActionKind) : Action := ⟨.player payer, kind⟩
private def defAct (kind : ActionKind) : Action := ⟨.player opponent, kind⟩

private def fight (fair heroQualifies defenderQualifies : Bool) : Option Bool := do
  let (card, talent) := if fair then (SUP.SUP_033_R, Talent.reviled) else (SUP.SUP_089_R, Talent.revered)
  let opponentHero := hero (if heroQualifies then some talent else none)
  let block := filler "Talent fights blocker" (if defenderQualifies then some talent else none)
  let first := filler "Talent fights deck card"
  let bottom := filler "Talent fights bottom card"
  let (s, _) ← placeCard (board [card, opponentHero, block, first, bottom]) opponent .hero opponentHero
  let (s, _) ← placeCard s payer .deck bottom
  let (s, _) ← placeCard s opponent .deck bottom
  let (s, top) ← placeCard s opponent .deck first
  let (s, one) ← placeInHand s opponent block
  let (s, two) ← placeInHand s opponent block
  let (s, source) ← placeInHand s payer card
  let opened ← runActions s (act (.playCard source) :: passBoth ++ passBoth)
  let blocked ← runActions opened [defAct (.defendCard one), defAct (.defendCard two), defAct .defendDone]
  let link ← blocked.combat.bind CombatChain.activeLink?
  let hit ← runActions blocked (passBoth ++ passBoth)
  let finished ← if heroQualifies then resolveSingleTrigger hit else some hit
  let returned := (finished.zone (.player payer .deck)).getLast?.any fun id =>
    (finished.cardDefOf? id).any (·.id == card.id)
  return card.wfBool && linkAttackPower blocked link == (if fair then 6 else 7) + (if defenderQualifies then 1 else 0) &&
    hit.pendingTriggers.length == (if heroQualifies then 1 else 0) &&
    returned == (fair && heroQualifies) && (finished.locate top).isNone == (!fair && heroQualifies)

#guard [false, true].all fun fair => [false, true].all fun heroQualifies =>
  [false, true].all fun defenderQualifies => fight fair heroQualifies defenderQualifies == some true

private def loot (arsenal pirate hasCard : Bool) : Option Bool := do
  let card := if arsenal then SEA.AGB_027_B else SEA.AGB_028_B
  let gold := DYN.DYN_243
  let sailor := crew pirate
  let victim := filler "Pirate loot victim"
  let zone := if arsenal then ZoneKind.arsenal else .hand
  let horizon := ELE.ELE_213
  let (s, source) ← placeInHand (board [card, gold, sailor, victim, horizon]) payer card
  let (s, _) ← if arsenal then placeCard s opponent .head horizon else some (s, ⟨0⟩)
  let (s, ally) ← placeCard s payer .permanent sailor
  let (s, target) ← if hasCard then placeCard s opponent zone victim else some (s, ⟨0⟩)
  let (s, spared) ← if hasCard then placeCard s opponent zone victim else some (s, ⟨0⟩)
  let s := if arsenal && hasCard then updateSingleObject s target Object.conceal else s
  let prepared ← runActions s (act (.playCard source) :: passBoth)
  let attacking ← runActions prepared (act (.activateAbility ally 0) :: passBoth ++ passBoth)
  let hit ← runActions attacking (defAct .defendDone :: passBoth ++ passBoth)
  let ready ← if pirate then resolveSingleTrigger hit else some hit
  let finished ← if !pirate || !hasCard then some ready else if !arsenal then
    runActions ready [defAct (.pickDiscardCard target)]
  else do
    let .chooseModal _ _ _ _ modes _ :: _ := ready.pending | none
    let chosen ← modes.findIdx? fun mode =>
      match mode with
      | .destroyThen (.declared id) _ => id == target
      | _ => false
    runActions ready [act (.pickMode chosen)]
  let landed := pirate && hasCard
  return card.wfBool && hit.pendingTriggers.length == (if pirate then 1 else 0) &&
    controlledPermanentCount finished payer gold.id == (if landed then 1 else 0) &&
    (!hasCard || ((finished.locate target).isNone == landed && finished.locate spared == some (.player opponent zone)))

#guard [false, true].all fun arsenal => [false, true].all fun pirate =>
  [false, true].all fun hasCard => loot arsenal pirate hasCard == some true

end FabTest.TalentFightsAndPirateLoot

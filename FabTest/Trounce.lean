module

import FabCards.HVY
import FabCards.DYN
import FabCards.TCC
import FabTest.CruSimulationFixtures
meta import FabCards.HVY
meta import FabCards.DYN
meta import FabCards.TCC
meta import FabTest.CruSimulationFixtures

namespace FabTest.Trounce

open Fab FabCards FabTest.CruSimulationFixtures

private def trounce := HVY.HVY_061_R
private def gold := DYN.DYN_243
private def might := TCC.TCC_105
private def vigor := TCC.TCC_107
private def hero : CardDef := {
  id := ⟨"Trounce Hero"⟩, front := { name := "Trounce Hero", types := [.hero], life := some 30 } }
private def strike (name : String) (power : Int) : CardDef := {
  id := ⟨name⟩, front := {
    name, types := [.action], subtypes := [.attack], power := some power,
    cost := some { actionPoints := 1 } } }
private def low := strike "Trounce Small" 3
private def high := strike "Trounce Large" 6

private def board : GameState :=
  let s : GameState := {
    config := .ccDuel, cards := ⟨[trounce, gold, might, vigor, hero, low, high]⟩
    active := some payer, turn := 3, phase := .actionPhase, turnOrder := [payer, opponent],
    pending := [.priority payer 0] }
  ((s.setLife payer 30).setLife opponent 30).setPool payer { actionPoints := 1 }

private def act (a : ActionKind) : Action := ⟨.player payer, a⟩
private def defend (a : ActionKind) : Action := ⟨.player opponent, a⟩

private def playClash (winSecond single : Bool) : Option Bool := do
  let (s, _) ← placeCard board payer .hero hero
  let (s, _) ← placeCard s opponent .hero hero
  let (s, attack) ← placeInHand s payer high
  let (s, block) ← placeInHand s opponent trounce
  let otherSecond := if winSecond then low else high
  let (s, firstSecond) ← if single then some (s, none) else
    (placeCard s payer .deck otherSecond).map fun (st, id) => (st, some id)
  let (s, secondSecond) ← if single then some (s, none) else
    (placeCard s opponent .deck (if winSecond then high else low)).map fun (st, id) => (st, some id)
  let (s, first) ← placeCard s payer .deck low
  let (s, second) ← placeCard s opponent .deck high
  let attacking ← runActions s (act (.playCard attack) :: passBoth ++ passBoth)
  let triggering ← runActions attacking [defend (.defendCard block), defend .defendDone]
  let resolved ← resolveSingleTrigger triggering
  let expected := single || winSecond
  let rewards := (resolved.zone (.player opponent .permanent)).filterMap (fun id => (resolved.cardDefOf? id).map (·.id))
  return trounce.wfBool &&
    resolved.zone (.player payer .deck) == firstSecond.toList ++ [first] &&
    resolved.zone (.player opponent .deck) == secondSecond.toList ++ [second] &&
    resolved.clashesWonThisTurn.count opponent == (if expected then 2 else 1) &&
    resolved.clashesWonThisTurn.count payer == (if expected then 0 else 1) &&
    rewards.length == (if expected then 3 else 0) &&
    (!expected || [gold.id, might.id, vigor.id].all rewards.contains)

#guard playClash true false == some true
#guard playClash false false == some true
#guard playClash false true == some true

end FabTest.Trounce

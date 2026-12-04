module

import FabCards.HVY
import FabCards.DYN
import FabCards.TCC
import FabTest.CruSimulationFixtures
meta import FabCards.HVY
meta import FabCards.DYN
meta import FabCards.TCC
meta import FabTest.CruSimulationFixtures

namespace FabTest.VictorGoldmane

open Fab FabCards FabTest.CruSimulationFixtures

private def adult := HVY.HVY_047
private def young := HVY.HVY_048
private def gold := DYN.DYN_243
private def aegis := HVY.HVY_051
private def prize := TCC.TCC_105
private def attack (name : String) (power : Int) : CardDef := {
  id := ⟨name⟩, front := { name, types := [.action], subtypes := [.attack], power := some power } }
private def weak := attack "Victor Weak" 1
private def mid := attack "Victor Medium" 4
private def strong := attack "Victor Strong" 8

private def board (hero : CardDef) : Option GameState := do
  let s : GameState := {
    config := .ccDuel, cards := ⟨[hero, gold, aegis, prize, weak, mid, strong]⟩
    active := some payer, turn := 3, phase := .actionPhase, turnOrder := [payer, opponent],
    pending := [.priority payer 0] }
  let (s, _) ← placeCard ((s.setLife payer 30).setLife opponent 30) payer .hero hero
  let (s, _) ← placeCard s opponent .hero hero
  return s

private def runEffect (s : GameState) (controller : PlayerId) (effect : Effect) :
    Option (GameState × List Event) :=
  (advance 64 { s with pending := [
    .run controller ⟨0⟩ false [] [effect], .flushTriggers, .priority payer 0] } []).toOption

private def ownsGoldDraw (hero : CardDef) : Option Bool := do
  let s ← board hero
  let (s, _) ← placeCard s payer .deck weak
  let (s, _) ← placeCard s payer .deck mid
  let goldToPayer := Effect.prim (.createToken (.seated payer) gold.id 1)
  let (foreign, _) ← runEffect s opponent goldToPayer
  let (setup, _) ← runEffect { s with phase := .setup } payer goldToPayer
  let (own, _) ← runEffect foreign payer goldToPayer
  let resolved ← resolveSingleTrigger own
  let (later, _) ← runEffect resolved payer goldToPayer
  return hero.wfBool && foreign.pendingTriggers.isEmpty && !foreign.ownEffectGoldThisTurn.contains payer &&
    setup.pendingTriggers.isEmpty && !setup.ownEffectGoldThisTurn.contains payer &&
    own.pendingTriggers.length == 1 && (resolved.zone (.player payer .hand)).length == 1 &&
    later.pendingTriggers.isEmpty && controlledPermanentCount later payer gold.id == 3

private def replacesClash (tie accept : Bool) : Option Bool := do
  let s ← board adult
  let (s, _) ← placeCard s payer .deck strong
  let (s, first) ← placeCard s payer .deck weak
  let (s, opposing) ← placeCard s opponent .deck (if tie then weak else mid)
  let (s, paidWith) ← placeCard s payer .permanent aegis
  let clash := Effect.prim (.clash (.seated opponent) (.winnerToken prize.id))
  let (waiting, revealed) ← runEffect s payer clash
  let choose := fun index => (⟨.player payer, .pickMode index⟩ : Action)
  let (paid, payment) ← (step 64 waiting (choose (if accept then 1 else 0))).toOption
  let (finished, outcome) ← if accept then (step 64 paid (choose 0)).toOption else some (paid, [])
  let expected := if accept then some payer else if tie then none else some opponent
  let allEvents := revealed ++ payment ++ outcome
  return !revealed.any (fun | .clashed _ _ _ => true | _ => false) &&
    allEvents.filter (fun | .clashed _ _ _ => true | _ => false) == [.clashed payer opponent expected] &&
    (finished.locate paidWith == some (.player payer .permanent)) == !accept &&
    ((finished.zone (.player payer .deck)).head? == some first) == !accept &&
    finished.zone (.player opponent .deck) == [opposing] &&
    controlledPermanentCount finished payer prize.id == (if accept then 1 else 0)

private def opposedPrizeDoesNotDraw : Option Bool := do
  let s ← board young
  let (s, _) ← placeCard s payer .deck weak
  let (s, _) ← placeCard s opponent .deck strong
  let (s, _) ← runEffect s payer (.prim (.clash (.seated opponent) (.winnerToken gold.id)))
  return controlledPermanentCount s opponent gold.id == 1 &&
    !s.ownEffectGoldThisTurn.contains opponent && s.pendingTriggers.isEmpty

#guard ownsGoldDraw adult == some true
#guard ownsGoldDraw young == some true
#guard [true, false].all fun tied => [true, false].all fun yes => replacesClash tied yes == some true
#guard opposedPrizeDoesNotDraw == some true

end FabTest.VictorGoldmane

module

import FabCards.HVY
import FabTest.CruSimulationFixtures
meta import FabCards.HVY
meta import FabTest.CruSimulationFixtures

namespace FabTest.AetherArcPonder

open Fab FabCards FabTest.CruSimulationFixtures

private def aetherArc := HVY.HVY_252_B
private def ponder := DYN.DYN_244
private def second : PlayerId := ⟨2⟩
private def third : PlayerId := ⟨3⟩

private def ward : CardDef := {
  id := ⟨"aether-arc-ward"⟩
  front := { name := "Fixture arcane shield", types := [.equipment], keywords := [.ward 1] } }

private def arc (multi firstShield secondShield amp : Bool) : Option Bool := do
  let seats := if multi then [payer, opponent, second, third] else [payer, opponent]
  let config := if multi then { (GameConfig.ccDuel) with format := .upf, mode := .upf 4 } else .ccDuel
  let s : GameState := {
    config, cards := ⟨[aetherArc, ponder, ward]⟩, active := some payer, turn := 2,
    phase := .actionPhase, turnOrder := seats, pending := [.priority payer 0] }
  let s := (seats.foldl (fun state seat => state.setLife seat 20) s).setPool payer { actionPoints := 1 }
  let s ← if firstShield then (placeCard s opponent .head ward).map Prod.fst else some s
  let s ← if multi && secondShield then (placeCard s second .head ward).map Prod.fst else some s
  let (s, card) ← placeInHand s payer aetherArc
  let paid ← runActions s [⟨.player payer, .playCard card⟩]
  let source ← (paid.zone .stack).head?
  let earlier : ArcaneDamage := { controller := payer, source, target := opponent, amount := 3 }
  let unrelated : ArcaneDamage := { earlier with target := second, permanentTarget := some ⟨500⟩ }
  let paid := { paid with arcaneDamageThisTurn := [earlier, unrelated] }
  let paid := if amp then (execPrim paid payer source [] (.amp .controller 2)).1 else paid
  let passed ← runActions paid (seats.map fun seat => ⟨.player seat, .pass⟩)
  let done ← match passed.pending with
    | .chooseDamageOrder _ _ _ _ .arcane :: _ =>
      runActions passed [⟨.player payer, .pickHeroTarget opponent⟩]
    | _ => some passed
  let first := 1 + (if amp then 2 else 0) - (if firstShield then 1 else 0)
  let latter := if secondShield then 0 else 1
  let rewards := (if first > 0 then 1 else 0) + (if multi then latter + 1 else 0)
  return aetherArc.wfBool && done.lifeOf payer == 20 && done.lifeOf opponent == 20 - Int.ofNat first &&
    (!multi || (done.lifeOf second == 20 - Int.ofNat latter && done.lifeOf third == 19)) &&
    controlledPermanentCount done payer ponder.id == rewards &&
    seats.all (fun seat => seat == payer || controlledPermanentCount done seat ponder.id == 0)

#guard arc false false false false == some true
#guard arc false true false false == some true
#guard arc false true false true == some true
#guard arc true false false false == some true
#guard arc true true true false == some true
#guard arc true true true true == some true

end FabTest.AetherArcPonder

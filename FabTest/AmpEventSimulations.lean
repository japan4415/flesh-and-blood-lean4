module

import FabCards.MST
import FabCards.OMN
import FabCards.ROS
import FabTest.CruSimulationFixtures
meta import FabCards.MST
meta import FabCards.OMN
meta import FabCards.ROS
meta import FabTest.CruSimulationFixtures

namespace FabTest.AmpEventSimulations

open Fab FabTest.CruSimulationFixtures

private def extra := FabCards.WTR.WTR_203_R
private def hero : CardDef :=
  { id := ⟨"amp-hero-fixture"⟩, front := { name := "Arcane fixture hero", types := [.hero] } }
private def ally : CardDef :=
  { id := ⟨"amp-ally-fixture"⟩,
    front := { name := "Arcane fixture ally", types := [.action], subtypes := [.ally], life := some 10 } }

private def board (cards : List CardDef := []) : GameState :=
  let s : GameState :=
    { config := .ccDuel, cards := ⟨[extra, hero, ally] ++ cards⟩, active := some payer, turn := 4
      phase := .actionPhase, turnOrder := [payer, opponent], pending := [.priority payer 0] }
  ((s.setLife payer 20).setLife opponent 20).setPool payer { resources := 6, actionPoints := 1 }

private def add (s : GameState) (player : PlayerId) (amount : Nat) : GameState :=
  (execPrim s player ⟨0⟩ [] (.amp .controller amount)).1

private def run (s : GameState) (player : PlayerId) (effects : List Effect) : Option (GameState × List Event) :=
  (advance 64 { s with pending := [.run player ⟨100⟩ false [] effects] } []).toOption

private def bonuses (s : GameState) (player : PlayerId := payer) : List Nat :=
  (ampReplacements s player).filterMap fun effect => match effect.action with
    | .ampDamage amount => some amount
    | _ => none

private def onlyFirstEvent : Option Bool := do
  let s := add (add (add (board []) payer 2) payer 1) opponent 4
  let (other, _) ← run s opponent [.prim (.dealDamage .arcane (.seated payer) (.const 1))]
  let (physical, _) ← run other payer [.prim (.dealDamage .physical (.seated opponent) (.const 1))]
  let (zero, _) ← run physical payer [.prim (.dealDamage .arcane (.seated opponent) (.const 0))]
  let arcane := Effect.prim (.dealDamage .arcane (.seated opponent) (.const 2))
  let (damaged, events) ← run zero payer [arcane, arcane]
  return other.lifeOf payer == 15 && bonuses other opponent == [] && bonuses zero == [2, 1] &&
    events == [.damageDealt opponent .arcane 5, .damageDealt opponent .arcane 2] &&
    bonuses damaged == [] && damaged.lifeOf opponent == 12

#guard onlyFirstEvent == some true

private def amplifiedThenPrevented : Option Bool := do
  let shield : ReplacementEffect :=
    { id := 1000, source := ⟨0⟩, controller := opponent, stage := .prevention, action := .shieldPrevent 6 }
  let ready := add { board [] with activeReplacements := [shield] } payer 3
  let hit := Effect.prim (.dealDamage .arcane (.seated opponent) (.const 2))
  let (prevented, first) ← run ready payer [hit]
  let (next, second) ← run prevented payer [hit]
  return first == [.arcaneDamagePrevented shield.source 5] &&
    bonuses prevented == [] && prevented.lifeOf opponent == 20 &&
    prevented.activeReplacements == [{ shield with action := .shieldPrevent 1 }] &&
    second == [.arcaneDamagePrevented shield.source 1, .damageDealt opponent .arcane 1] &&
    next.lifeOf opponent == 19 && next.activeReplacements.isEmpty

#guard amplifiedThenPrevented == some true

private def multiTarget (first : PlayerId) : Option Bool := do
  let start := add (board []) payer 3
  let (choosing, _) ← run start payer [.prim (.dealArcaneDamageToPair .controller (.seated opponent) 2)]
  let .chooseDamageOrder player _ _ _ .arcane :: _ := choosing.pending | none
  let (finished, _) ← (step 64 choosing ⟨.player payer, .pickHeroTarget first⟩).toOption
  return player == payer && choosing.lifeOf payer == 20 && choosing.lifeOf opponent == 20 &&
    finished.lifeOf payer == (if first == payer then 15 else 18) &&
    finished.lifeOf opponent == (if first == opponent then 15 else 18) && bonuses finished == []

#guard [payer, opponent].all fun first => multiTarget first == some true

private def living (spell : CardDef) (damage : Nat) : Option Bool := do
  let start := add (board [spell]) payer 2
  let (s, target) ← placeCard start opponent .permanent ally
  let (s, hand) ← placeInHand s payer spell
  let announced ← runActions s [⟨.player payer, .playCard hand⟩]
  let dealt ← runActions announced (⟨.player payer, .pickObjectTarget target⟩ :: passBoth)
  let (reserved, _) ← run s payer [.prim (.dealDamageToLiving .arcane (.declared ⟨9000⟩) (.const 2))]
  let discarded ← runActions s (⟨.player payer, .activateAbility hand 0⟩ :: passBoth)
  return (dealt.obj? target).any (fun obj => obj.life == some (10 - Int.ofNat (damage + 2))) &&
    dealt.lifeOf opponent == 20 && bonuses dealt == [] && bonuses reserved == [2] &&
    bonuses discarded == [2, 1] && (discarded.zone (.player payer .hand)).isEmpty

#guard [(FabCards.ROS.ROS_186_R, 3), (FabCards.ROS.ROS_187_Y, 2), (FabCards.ROS.ROS_188_B, 1),
  (FabCards.ROS.ROS_204_R, 4), (FabCards.ROS.ROS_205_Y, 3), (FabCards.ROS.ROS_206_B, 2)].all fun (card, amount) =>
    living card amount == some true

private def fired (card : CardDef) (amount : Nat) : Option Bool := do
  let (s, id) ← placeInHand (board [card]) payer card
  let settled ← runActions s (⟨.player payer, .playCard id⟩ :: passBoth)
  let (cleared, _) ← (advance 64 { settled with pending := [.endTurnCleanup payer] } []).toOption
  return bonuses settled == [amount] && bonuses cleared == [] && (settled.poolOf payer).actionPoints == 1

#guard [(FabCards.ROS.ROS_078_B, 1), (FabCards.ROS.ROS_192_R, 3),
  (FabCards.ROS.ROS_193_Y, 2), (FabCards.ROS.ROS_194_B, 1)].all fun (card, amount) => fired card amount == some true

private def kindle (holding : Bool) : Option Bool := do
  let card := FabCards.MST.MST_234_R
  let (s, top) ← placeCard (board [card]) payer .deck extra
  let ready ← if holding then (placeInHand s payer extra).map Prod.fst else some s
  let (s, source) ← placeInHand ready payer card
  let settled ← runActions s (⟨.player payer, .playCard source⟩ :: passBoth)
  return bonuses settled == [1] && (settled.locate top).isSome == holding

#guard [true, false].all fun holding => kindle holding == some true

private def equipment (withTap : Bool) : Option Bool := do
  let card := if withTap then FabCards.OMN.OMN_097 else FabCards.ROS.ROS_165
  let (s, heroId) ← placeCard (board [card]) payer .hero hero
  let (s, source) ← placeCard s payer .arms card
  let settled ← runActions s (⟨.player payer, .activateAbility source 0⟩ :: passBoth)
  return (settled.locate source).isNone && bonuses settled == [1] &&
    (settled.obj? heroId).any (·.tapped) == withTap && (settled.poolOf payer).actionPoints == 1

#guard [true, false].all fun withTap => equipment withTap == some true

end FabTest.AmpEventSimulations

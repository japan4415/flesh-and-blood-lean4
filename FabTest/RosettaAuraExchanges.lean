module

import FabCards.ROS
import FabTest.CruSimulationFixtures
meta import FabCards.ROS
meta import FabTest.CruSimulationFixtures

namespace FabTest.RosettaAuraExchanges

open Fab FabCards FabTest.CruSimulationFixtures

private def runeblade : CardDef :=
  { id := ⟨"Fixture Runeblade attack"⟩
    front := {
      name := "Fixture Runeblade attack", types := [.action], subtypes := [.attack],
      supertypes := [.class_ .runeblade], power := some 3, cost := some { actionPoints := 1 } } }

private def aura : CardDef :=
  { id := ⟨"Fixture aura"⟩
    front := { name := "Fixture aura", types := [.action], subtypes := [.aura] } }

private def damage : CardDef :=
  { id := ⟨"Fixture arcane damage"⟩
    front := {
      name := "Fixture arcane damage", types := [.instant],
      playEffect := some { body := .prim (.dealDamage .arcane (.seated opponent) (.const 1)) } } }

private def third : PlayerId := ⟨2⟩
private def act (kind : ActionKind) : Action := ⟨.player payer, kind⟩
private def other (kind : ActionKind) : Action := ⟨.player opponent, kind⟩

private def board (card : CardDef) (multiplayer : Bool := false) : GameState :=
  let players := if multiplayer then [payer, opponent, third] else [payer, opponent]
  let s : GameState := {
    config := if multiplayer then { format := .upf, mode := .upf 3 } else .ccDuel,
    cards := ⟨[card, runeblade, aura, damage, ARC.runechantToken]⟩,
    active := some payer, turn := 6, phase := .actionPhase, turnOrder := players,
    pending := [.priority payer 0] }
  (players.foldl (fun state player => state.setLife player 20) s).setPool payer { resources := 8, actionPoints := 4 }

private def condemn (card : CardDef) (bonus : Nat) (accept : Bool) : Option Bool := do
  let seed := board card true
  let (s, _) ← placeCard seed payer .permanent aura
  let (s, _) ← placeCard s opponent .permanent aura
  let (s, _) ← placeCard s opponent .permanent aura
  let (s, _) ← placeCard s third .permanent aura
  let (s, _) ← placeCard s third .permanent aura
  let (s, hand) ← placeInHand s payer card
  let passes := passBoth ++ [⟨.player third, .pass⟩]
  let choosing ← runActions s (act (.playCard hand) :: passes)
  let own ← runActions choosing [act (.pickMode (if accept then 1 else 0))]
  let actions : List Action := if accept then [other (.pickMode 0), ⟨.player third, .pickMode 1⟩] else []
  let done ← runActions own actions
  let (done, attack) ← placeInHand done payer runeblade
  let declared ← runActions done [act (.playCard attack)]
  let aimed ← runActions declared [act (.pickHeroTarget opponent)]
  let attacking ← runActions aimed passes
  let link ← attacking.combat.bind CombatChain.activeLink?
  return card.front.wfBool && linkAttackPower attacking link == 3 + bonus &&
    (done.zone (.player payer .permanent)).length == (if accept then 0 else 1) &&
    [opponent, third].all fun player =>
      (done.zone (.player player .permanent)).length == (if accept then 1 else 2)

#guard [(ROS.ROS_127_R, 3), (ROS.ROS_128_Y, 2), (ROS.ROS_129_B, 1)].all fun (card, bonus) =>
  [false, true].all fun accept => condemn card bonus accept == some true

private def cussing (card : CardDef) (count : Nat) (owner : PlayerId) : Option Bool := do
  let (s, permanent) ← placeCard (board card) owner .permanent card
  let (s, spell) ← placeInHand s payer damage
  let damaged ← runActions s (act (.playCard spell) :: passBoth)
  let destroyed ← resolveSingleTrigger damaged
  let done ← if owner == payer then resolveSingleTrigger destroyed else some destroyed
  let tokens := (done.zone (.player owner .permanent)).countP fun id =>
    (done.cardDefOf? id).any (·.id == ARC.runechantToken.id)
  return card.front.wfBool && damaged.lifeOf opponent == 19 && (done.locate permanent).isNone &&
    tokens == (if owner == payer then count else 0)

#guard [(ROS.ROS_152_R, 3), (ROS.ROS_153_Y, 2), (ROS.ROS_154_B, 1)].all fun (card, count) =>
  [payer, opponent].all fun owner => cussing card count owner == some true

end FabTest.RosettaAuraExchanges

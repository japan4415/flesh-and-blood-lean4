module

import FabCards.DTD
import FabCards.SUP
import FabTest.CruSimulationFixtures
meta import FabCards.DTD
meta import FabCards.SUP
meta import FabTest.CruSimulationFixtures

namespace FabTest.LightDefenseAndToughness

open Fab FabCards FabTest.CruSimulationFixtures

private def board (cards : List CardDef) : GameState :=
  let s : GameState :=
    { config := .ccDuel, cards := ⟨cards⟩, turn := 5, active := some opponent
      turnOrder := [payer, opponent], phase := .actionPhase, pending := [.priority opponent 0] }
  ((s.setLife payer 30).setLife opponent 30).setPool opponent { resources := 8, actionPoints := 2 }

private def fixtureAttack (shadow : Bool) : CardDef :=
  { id := ⟨"light-defense-fixture-attack"⟩
    front := { name := "Fixture attack", types := [.action], subtypes := [.attack],
               supertypes := if shadow then [.talent .shadow] else [.generic]
               cost := some { actionPoints := 1 }, power := some 4 } }

private def lightCard : CardDef :=
  { id := ⟨"light-defense-fixture-card"⟩
    front := { name := "Fixture Light card", types := [.action], supertypes := [.talent .light]
               defense := some 3, cost := some { actionPoints := 1 } } }

private def equipment : CardDef :=
  { id := ⟨"light-defense-fixture-equipment"⟩
    front := { name := "Fixture Light equipment", types := [.equipment], subtypes := [.head]
               supertypes := [.talent .light], defense := some 2 } }

private def neutralCard : CardDef :=
  { lightCard with id := ⟨"neutral-defense-fixture"⟩, front := { lightCard.front with supertypes := [] } }

private def defense (s : GameState) (id : ObjId) : Option Int :=
  (s.characteristics id).bind (·.defense)

private def act (kind : ActionKind) : Action := ⟨.player payer, kind⟩
private def rival (kind : ActionKind) : Action := ⟨.player opponent, kind⟩

private def enterAttack (s : GameState) (card : CardDef) : Option GameState := do
  let (s, attack) ← placeInHand s opponent card
  runActions s (rival (.playCard attack) :: passBoth.reverse ++ passBoth.reverse)

private def daybreak (card : CardDef) (shadow : Bool) : Option Bool := do
  let attack := fixtureAttack shadow
  let (s, blocker) ← placeInHand (board [card, attack, lightCard, equipment, neutralCard]) payer card
  let (s, ownLight) ← placeInHand s payer lightCard
  let (s, opposingLight) ← placeInHand s opponent lightCard
  let (s, ownGear) ← placeCard s payer .head equipment
  let (s, neutral) ← placeInHand s payer neutralCard
  let attacking ← enterAttack s attack
  let declared ← runActions attacking [act (.defendCard blocker), act .defendDone]
  let done ← if shadow then resolveSingleTrigger declared else some declared
  let expired := (closeCombatChainStep done).1
  let eligible := if shadow then some 4 else some 3
  return card.wfBool && defense done ownLight == eligible && defense done opposingLight == eligible &&
    defense done ownGear == some 2 && defense done neutral == some 3 &&
    defense expired ownLight == some 3 && defense expired opposingLight == some 3

#guard [DTD.DTD_094_R, DTD.DTD_095_Y, DTD.DTD_096_B].all fun card =>
  [false, true].all fun shadow => daybreak card shadow == some true

private def toughness (zone : ZoneKind) : Option Bool := do
  let card := SUP.SUP_020_Y
  let token := SUP.SUP_241
  let attack := fixtureAttack false
  let (s, stored) ← placeCard (board [card, token, attack]) payer zone card
  let s := if zone == .arsenal then updateSingleObject s stored (fun obj => { obj with faceDown := true }) else s
  let source : ObjId := ⟨0⟩
  let (withToken, events, _) := execPrim s payer source [] (.createToken .controller token.id 1)
  let credited := queueRuleEventTriggers withToken events
  let [tokenId] := credited.zone (.player payer .permanent) | none
  let gone := (destroyObject credited tokenId).1
  let next := { gone.startTurnEffects with active := some opponent, turn := gone.turn + 1 }
  let canDefend ← if zone == .arsenal then do
      let live ← enterAttack gone attack
      let stale ← enterAttack next attack
      some ((legalActions live).contains (act (.defendCard stored)) &&
        !(legalActions stale).contains (act (.defendCard stored)))
    else some true
  return card.wfBool && defense s stored == some 0 && !hasAmbush s stored &&
    defense gone stored == some 3 && hasAmbush gone stored &&
    defense next stored == some 0 && !hasAmbush next stored && canDefend

#guard [ZoneKind.hand, .arsenal, .deck, .graveyard].all fun zone => toughness zone == some true

end FabTest.LightDefenseAndToughness

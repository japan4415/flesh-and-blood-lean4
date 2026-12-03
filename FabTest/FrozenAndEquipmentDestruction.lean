module

import FabCards.HNT
import FabCards.PEN
import FabCards.UPR
import FabTest.CruSimulationFixtures
meta import FabCards.HNT
meta import FabCards.PEN
meta import FabCards.UPR
meta import FabTest.CruSimulationFixtures

namespace FabTest.FrozenAndEquipmentDestruction

open Fab FabCards FabTest.CruSimulationFixtures

private def attack : CardDef :=
  { id := ⟨"Fixture attack for equipment penalties"⟩
    front := {
      name := "Fixture attack for equipment penalties", cost := some { actionPoints := 1 },
      types := [.action], subtypes := [.attack], power := some 4 } }

private def armor : CardDef :=
  { id := ⟨"Fixture vulnerable armor"⟩
    front := { name := "Fixture vulnerable armor", types := [.equipment], subtypes := [.head], defense := some 1 } }

private def board (card : CardDef) : GameState :=
  let s : GameState := {
    config := .ccDuel, cards := ⟨[card, attack, armor]⟩, active := some payer,
    turn := 4, phase := .actionPhase, turnOrder := [payer, opponent], pending := [.priority payer 0] }
  (((s.setLife payer 30).setLife opponent 30).setPool payer { resources := 8, actionPoints := 2 })
    |>.setPool opponent { resources := 4 }

private def act (p : PlayerId) (kind : ActionKind) : Action := ⟨.player p, kind⟩

private def finishHit (state : GameState) : Option GameState := do
  let defending ← runActions state passBoth
  runActions defending (act opponent .defendDone :: passBoth ++ passBoth)

private def conquer (card : CardDef) (pay : Bool) (mode : Nat) : Option Bool := do
  let (s, head) ← placeCard (board card) opponent .head armor
  let (s, hidden) ← placeCard s opponent .arsenal attack
  let s := updateSingleObject s hidden fun obj => { obj with faceDown := true }
  let (s, hand) ← placeInHand s payer card
  let frozen := (execPrim s payer hand [] (.freezeChosenObject head)).1
  let frozen := (execPrim frozen payer hand [] (.freezeChosenObject hidden)).1
  let attacking ← runActions frozen (act payer (.playCard hand) :: passBoth)
  let hit ← finishHit attacking
  let paying ← resolveSingleTrigger hit
  let awaiting ← runActions paying [act opponent (.pickMay pay)]
  let resolved ← if pay then some awaiting else runActions awaiting [act payer (.pickMode mode)]
  return card.front.wfBool &&
    (resolved.poolOf opponent).resources == (if pay then 2 else 4) &&
    (resolved.locate hidden == none) == (!pay && mode == 1) &&
    (resolved.locate head == none) == (!pay && mode == 2)

#guard [PEN.PEN_231_R, PEN.PEN_232_Y, PEN.PEN_233_B].all fun card =>
  conquer card true 0 == some true &&
  [0, 1, 2].all (fun mode => conquer card false mode == some true)

private def liquefy (prior : Nat) : Option Bool := do
  let card := UPR.UPR_087_R
  let (s, vulnerable) ← placeCard (board card) opponent .head armor
  let (s, hand) ← placeInHand s payer attack
  let (s, response) ← placeInHand s payer card
  let older : ChainLink := {
    linkId := ⟨1⟩, attacker := payer, defender := opponent,
    attackLki := captureLki s hand payer }
  let prepared := { s with combat := some { step := .resolution, links := List.replicate prior older } }
  let attacking ← runActions prepared (act payer (.playCard hand) :: passBoth)
  let active ← attacking.combat.bind CombatChain.activeLink?
  let source ← active.attack
  let defending ← runActions attacking passBoth
  let reacting ← runActions defending (act opponent .defendDone :: passBoth)
  let responding ← runActions reacting [act payer (.playCard response), act payer (.pickObjectTarget source)]
  let resolved ← runActions responding passBoth
  let after ← resolved.combat.bind CombatChain.activeLink?
  let pending ← runActions resolved passBoth
  let finished ← if prior + 1 >= 4 then resolveSingleTrigger pending else some pending
  return card.front.wfBool && active.linkId.n == prior + 1 &&
    after.grantedAbilities.length == (if prior + 1 >= 4 then 1 else 0) &&
    (finished.locate vulnerable == none) == decide (prior + 1 ≥ 4)

#guard liquefy 2 == some true && liquefy 3 == some true

private def scale (draconic : Bool) : Option Bool := do
  let printed := HNT.HNT_076_R
  let card := if draconic then
    { printed with front := { printed.front with supertypes := .talent .draconic :: printed.front.supertypes } }
    else printed
  let (s, vulnerable) ← placeCard (board card) opponent .head armor
  let (s, hand) ← placeInHand s payer card
  let attacked ← runActions s (act payer (.playCard hand) :: passBoth)
  let ready ← resolveSingleTrigger attacked
  let hit ← finishHit ready
  let finished ← if draconic then resolveSingleTrigger hit else some hit
  return card.front.wfBool && (finished.locate vulnerable == none) == draconic

#guard scale true == some true && scale false == some true

end FabTest.FrozenAndEquipmentDestruction

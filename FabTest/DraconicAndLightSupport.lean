module

import FabCards.DTD
import FabCards.UPR
import FabTest.CruSimulationFixtures
meta import FabCards.DTD
meta import FabCards.UPR
meta import FabTest.CruSimulationFixtures

namespace FabTest.DraconicAndLightSupport

open Fab FabCards FabTest.CruSimulationFixtures

private def strike (name : String) (power : Int) : CardDef :=
  { id := ⟨name⟩
    front := {
      name, types := [.action], subtypes := [.attack], power := some power,
      defense := some 3, cost := some { actionPoints := 1 }, keywords := [.goAgain] } }

private def flame : CardDef := strike "Phoenix Flame" 1
private def otherStrike : CardDef := strike "Fixture other draconic attack" 2

private def board (cards : List CardDef) (acting : PlayerId := payer) : GameState :=
  let s : GameState :=
    { config := .ccDuel, cards := ⟨cards ++ [flame, otherStrike]⟩, active := some acting,
      turn := 6, phase := .actionPhase, turnOrder := [payer, opponent], pending := [.priority acting 0] }
  let s := ((s.setLife payer 40).setLife opponent 40).setPool payer { actionPoints := 5, resources := 10 }
  s.setPool opponent { actionPoints := 5, resources := 10 }

private def act (kind : ActionKind) : Action := ⟨.player payer, kind⟩
private def opp (kind : ActionKind) : Action := ⟨.player opponent, kind⟩

private def playAttack (s : GameState) (card : CardDef) : Option GameState := do
  let (s, attack) ← placeInHand s payer card
  runActions s (act (.playCard attack) :: passBoth)

private def hit (s : GameState) : Option GameState :=
  runActions s (passBoth ++ [opp .defendDone] ++ passBoth ++ passBoth)

private def priorAttack (s : GameState) (card : CardDef) : Option GameState := do
  let attacking ← playAttack s card
  let dealt ← hit attacking
  runActions dealt passBoth

private def phoenix (count : Nat) : Option Bool := do
  let card := UPR.UPR_048_R
  let s ← (List.range 3).foldlM (fun state _ => (placeCard state payer .deck otherStrike).map Prod.fst) (board [card])
  let ready ← (List.replicate count flame).foldlM priorAttack s
  let attacking ← playAttack ready card
  let link ← attacking.combat.bind CombatChain.activeLink?
  let dealt ← hit attacking
  let settled ← if count ≥ 3 then resolveSingleTrigger dealt else some dealt
  return card.front.wfBool && linkHasKeyword attacking link .goAgain == (count ≥ 1) &&
    linkAttackPower attacking link == (if count ≥ 2 then 5 else 3) &&
    (settled.zone (.player payer .hand)).length == (if count ≥ 3 then 3 else 0)

#guard (List.range 4).all fun n => phoenix n == some true

private def rise (fourth : Bool) : Option Bool := do
  let card := UPR.UPR_091_R
  let s ← priorAttack (board [card]) flame
  let first ← (s.combat.bind (·.links.head?)).bind (·.attack)
  let s ← priorAttack s flame
  let s ← if fourth then priorAttack s otherStrike else some s
  let attacking ← playAttack s card
  let link ← attacking.combat.bind CombatChain.activeLink?
  let (reduced, _) ← moveObj attacking first (.player payer .graveyard)
  return card.front.wfBool && linkHasKeyword attacking link .dominate == fourth &&
    linkAttackPower attacking link == (if fourth then 7 else 3) &&
    linkAttackPower reduced link == (if fourth then 5 else 3)

#guard [false, true].all fun fourth => rise fourth == some true

private def tide (basePower : Int) : Option Bool := do
  let equipment := UPR.UPR_159
  let raw := strike "Fixture Flippers attack" 2
  let attack := { raw with front := { raw.front with keywords := [] } }
  let (s, boots) ← placeCard (board [equipment, attack]) payer .legs equipment
  let attacking ← playAttack s attack
  let link ← attacking.combat.bind CombatChain.activeLink?
  let source ← link.attack
  let modifiers : List ContinuousEffect := [
    { id := 1, source, controller := payer, target := .obj source, op := .setBasePower basePower,
      duration := .thisChainLink, timestamp := ⟨1⟩ },
    { id := 2, source, controller := payer, target := .obj source, op := .addPower 5,
      duration := .thisChainLink, timestamp := ⟨2⟩ } ]
  let defending ← runActions { attacking with activeEffects := modifiers } (passBoth ++ [opp .defendDone] ++ passBoth)
  let activate := act (.activateAbility boots 0 (some source))
  let allowed := (legalActions defending).contains activate
  let settled ← if allowed then runActions defending (activate :: passBoth) else some defending
  let final ← settled.combat.bind CombatChain.activeLink?
  return equipment.front.wfBool && allowed == (basePower ≤ 2) &&
    linkHasKeyword settled final .goAgain == allowed && (settled.locate boots).isNone == allowed

#guard [2, 3].all fun base => tide base == some true

private def aura (name : String) (color : ColorStrip) : CardDef :=
  { id := ⟨name⟩
    front := { name, color := some color, types := [.action], subtypes := [.aura], cost := some { actionPoints := 1 } } }

private def cleanse (card : CardDef) (color : ColorStrip) : Option Bool := do
  let target := aura "Fixture aura on stack" color
  let wrong := aura "Fixture mismatching aura" (if color == .red then .yellow else .red)
  let (s, source) ← placeInHand (board [card, target, wrong] opponent) payer card
  let (s, waiting) ← placeInHand s opponent target
  let (s, mismatching) ← placeCard s opponent .permanent wrong
  let waiting ← runActions s [opp (.playCard waiting), opp .pass]
  let [layer] := waiting.zone .stack | none
  let play := act (.playCard source true)
  let timed := { waiting with cardsEnteredSoulThisTurn := [payer] }
  let choosing ← runActions timed [play]
  let valid := act (.pickObjectTarget layer)
  let selected ← runActions choosing (valid :: passBoth)
  return card.front.wfBool && !(legalActions waiting).contains play &&
    !(legalActions choosing).contains (act (.pickObjectTarget mismatching)) &&
    selected.locate layer == none && selected.locate mismatching == some (.player opponent .permanent) &&
    (selected.zone (.player opponent .graveyard)).any (fun id => (selected.cardDefOf? id).any (·.id == target.id))

#guard [(DTD.DTD_088_R, .red), (DTD.DTD_089_Y, .yellow), (DTD.DTD_090_B, .blue)].all fun (card, color) =>
  cleanse card color == some true

private def shield (card : CardDef) (prevention : Int) : Option Bool := do
  let plain := strike "Fixture Generic damage" 3
  let shadow := strike "Fixture Shadow damage" 3
  let shadow := { shadow with front := { shadow.front with supertypes := [.talent .shadow] } }
  let (s, shielding) ← placeInHand (board [card, plain, shadow]) payer card
  let (s, genericSource) ← placeCard s opponent .permanent plain
  let (s, shadowSource) ← placeCard s opponent .permanent shadow
  let ready ← runActions s (act (.playCard shielding) :: passBoth)
  let (afterGeneric, _) := applyDamageWithPrevention ready payer .physical 2 (some (opponent, genericSource))
  let (afterShadow, _) := applyDamageWithPrevention afterGeneric payer .arcane 1 (some (opponent, shadowSource))
  let (spent, _) := applyDamageWithPrevention afterShadow payer .physical 5 (some (opponent, shadowSource))
  let (afterProtectedHit, _) := applyDamageWithPrevention ready payer .physical 5 (some (opponent, shadowSource))
  return card.front.wfBool && ready.activeReplacements.length == 1 && afterGeneric.lifeOf payer == 38 &&
    afterShadow.lifeOf payer == 38 && spent.lifeOf payer == 33 &&
    afterProtectedHit.lifeOf payer == 35 + prevention

#guard [(DTD.DTD_100_R, 4), (DTD.DTD_101_Y, 3), (DTD.DTD_102_B, 2)].all fun (card, amount) =>
  shield card amount == some true

end FabTest.DraconicAndLightSupport

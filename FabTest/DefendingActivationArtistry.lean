module

import FabCards.IAR
import FabCards.MPW
import FabCards.SEA
import FabTest.CruSimulationFixtures
meta import FabCards.IAR
meta import FabCards.MPW
meta import FabCards.SEA
meta import FabTest.CruSimulationFixtures

namespace FabTest.DefendingActivationArtistry

open Fab FabCards FabTest.CruSimulationFixtures

private def strike := WTR.WTR_203_R
private def blade : CardDef :=
  { id := ⟨"Fixture sword"⟩
    front := {
      name := "Fixture sword", types := [.weapon], subtypes := [.sword, .twoHanded], power := some 2,
      abilities := [WTR.weaponAttackAbility 1] } }
private def defenseReaction : CardDef :=
  { id := ⟨"Fixture defense reaction"⟩
    front := {
      name := "Fixture defense reaction", types := [.defenseReaction], cost := some {}, defense := some 3 } }

private def board (cards : List CardDef) : GameState :=
  let s : GameState := {
    config := .ccDuel, cards := ⟨cards ++ [strike, blade, defenseReaction]⟩,
    active := some payer, turn := 8, phase := .actionPhase, turnOrder := [payer, opponent],
    pending := [.priority payer 0] }
  ((s.setLife payer 30).setLife opponent 40).setPool payer { resources := 10, actionPoints := 4 }

private def act (kind : ActionKind) : Action := ⟨.player payer, kind⟩
private def defend (kind : ActionKind) : Action := ⟨.player opponent, kind⟩

private def rally (card : CardDef) (banishing : Bool) : Option Bool := do
  let (s, hand) ← placeInHand (board [card]) opponent card
  let (s, cost) ← placeInHand s opponent strike
  let (s, spare) ← placeInHand s opponent strike
  let (s, source) ← placeInHand s payer strike
  let attacked ← runActions s (act (.playCard source) :: passBoth ++ passBoth)
  let blocked ← runActions attacked [defend (.defendCard hand), defend .defendDone]
  let link ← blocked.combat.bind CombatChain.activeLink?
  let [blocker] ← some link.defending | none
  let ready ← runActions blocked [act .pass]
  let activate := defend (.activateAbility blocker 0)
  let finished ← runActions ready ([activate, defend (.pickHandCostCard cost)] ++ passBoth.reverse)
  let defending ← finished.combat.bind CombatChain.activeLink?
  let destination := Zone.player opponent (if banishing then .banished else .graveyard)
  let [paid] ← some (finished.zone destination) | none
  let retry := { finished with pending := [.priority opponent 0] }
  return (finished.locate cost).isNone && (finished.locate spare).isSome &&
    (finished.obj? paid).any (!·.faceDown) && (finished.cardDefOf? paid).any (·.id == strike.id) &&
    linkTotalDefense finished defending == (card.front.defense.getD 0).toNat + (if banishing then 2 else 3) &&
    !(legalActions retry).contains activate

#guard [SEA.SEA_223_R, SEA.SEA_224_Y, SEA.SEA_225_B].all fun card => rally card false == some true
#guard [IAR.IAR_171_R, IAR.IAR_172_Y, IAR.IAR_173_B].all fun card => rally card true == some true

private def swordReaction (sword : CardDef) (counter : Bool) (cards : List CardDef) :
    Option (GameState × ObjId × ObjId) := do
  let (s, weapon) ← placeCard (board (sword :: cards)) payer .weapon sword
  let s := if counter then updateSingleObject s weapon (·.addCounterVal .plusOnePower 1) else s
  let (s, block) ← placeInHand s opponent strike
  let (s, reaction) ← placeInHand s opponent defenseReaction
  let attacked ← runActions s (act (.attackWeapon weapon) :: passBoth ++ passBoth)
  let defending ← runActions attacked [defend (.defendCard block), defend .defendDone]
  let ready ← runActions defending passBoth
  return (ready, weapon, reaction)

private def playDefender (s : GameState) (id : ObjId) : Option GameState :=
  runActions s ([act .pass, defend (.playCard id)] ++ passBoth.reverse)

private def durendal (counter : Bool) : Option Bool := do
  let (s, weapon, reaction) ← swordReaction MPW.MPW_008 counter []
  let defended ← playDefender s reaction
  let link ← defended.combat.bind CombatChain.activeLink?
  let baseline := (strike.front.defense.getD 0).toNat + 3
  let withoutCounter := updateSingleObject defended weapon (·.removeCounterVal .plusOnePower 1)
  return linkTotalDefense defended link == baseline - (if counter then 1 else 0) &&
    linkTotalDefense withoutCounter link == baseline

#guard [true, false].all fun counter => durendal counter == some true

private def artistry (card : CardDef) (bonus : Nat) (sharpened : Bool) : Option Bool := do
  let (s, weapon, reaction) ← swordReaction blade false [card]
  let s := if sharpened then (execPrim s payer ⟨0⟩ [] (.sharpen (.declared weapon))).1 else s
  let (s, held) ← placeInHand s payer card
  let increased ← runActions s (act (.playCard held) :: passBoth)
  let defended ← playDefender increased reaction
  let link ← defended.combat.bind CombatChain.activeLink?
  let baseline := (strike.front.defense.getD 0).toNat + 3
  return linkAttackPower defended link == 2 + bonus + (if sharpened then 1 else 0) &&
    linkTotalDefense defended link == baseline - if sharpened then 1 else 0

#guard [(MPW.MPW_039_R, 3), (MPW.MPW_040_Y, 2), (MPW.MPW_041_B, 1)].all fun (card, bonus) =>
  [true, false].all fun sharpened => artistry card bonus sharpened == some true

private def gauntlets : Option Bool := do
  let card := MPW.MPW_015
  let (s, _, reaction) ← swordReaction blade false [card]
  let (s, gear) ← placeCard s payer .arms card
  let link ← s.combat.bind CombatChain.activeLink?
  let target ← link.attack
  let penalized ← runActions s (act (.activateAbility gear 0 (some target)) :: passBoth)
  let defended ← playDefender penalized reaction
  let finished ← defended.combat.bind CombatChain.activeLink?
  return (defended.locate gear).isNone && linkTotalDefense defended finished ==
    (strike.front.defense.getD 0).toNat + 2

#guard gauntlets == some true

end FabTest.DefendingActivationArtistry

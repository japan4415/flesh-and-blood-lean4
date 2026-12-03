module

import FabCards.PEN
import FabTest.CruSimulationFixtures
meta import FabCards.PEN
meta import FabTest.CruSimulationFixtures

namespace FabTest.LiveAttackBonuses

open Fab FabCards FabTest.CruSimulationFixtures

private def attack (tags : List Supertype) (color : ColorStrip) (keywords : List KeywordInst) : CardDef :=
  { id := ⟨"live-bonus-fixture-attack"⟩
    front := { name := "Fixture attack", supertypes := tags, types := [.action], subtypes := [.attack]
               color := some color, power := some 3, keywords } }

private def attackWith (spell card : CardDef) : Option (GameState × ChainLink × ObjId) := do
  let s : GameState :=
    { config := .ccDuel, cards := ⟨[spell, card]⟩, active := some payer,
      turn := 2, turnOrder := [payer, opponent], phase := .actionPhase, pending := [.priority payer 0] }
  let s := ((s.setLife payer 40).setLife opponent 40).setPool payer { actionPoints := 2 }
  let (s, bonus) ← placeInHand s payer spell
  let (ready, source) ← placeInHand s payer card
  let applied ← runActions ready (⟨.player payer, .playCard bonus⟩ :: passBoth)
  let entered ← runActions applied (⟨.player payer, .playCard source⟩ :: passBoth)
  let link ← entered.combat.bind CombatChain.activeLink?
  let id ← link.attack
  return (entered, link, id)

private def mist (color : ColorStrip) (ephemeral : Bool) : Option Bool := do
  let spell := PEN.PEN_267_B
  let card := attack [.talent .mystic] color (if ephemeral then [.ephemeral] else [])
  let (s, link, _) ← attackWith spell card
  let expected := if color == .blue || ephemeral then 4 else 3
  return spell.wfBool && linkAttackPower s link == expected &&
    linkAttackPower s.finishTurnEffects link == 3

#guard [ColorStrip.red, .yellow, .blue].all fun color =>
  [true, false].all fun isEphemeral => mist color isEphemeral == some true

private def ion (tags : List Supertype) (printed : Bool) (qualifies : Bool) : Option Bool := do
  let spell := PEN.PEN_242_Y
  let card := attack tags .yellow (if printed then [.goAgain] else [])
  let (s, link, id) ← attackWith spell card
  let gain := applyChainLinkMod s opponent id [] (.obj (.declared id)) (.grantKeyword .goAgain) .thisTurn
  let loss : ContinuousEffect :=
    { id := gain.nextTimestamp, source := id, controller := opponent, target := .obj id
      op := .loseKeyword .goAgain, duration := .thisCombatChain, timestamp := ⟨gain.nextTimestamp⟩ }
  let removed := { gain with activeEffects := gain.activeEffects ++ [loss] }
  return spell.wfBool && linkAttackPower s link == (if printed && qualifies then 4 else 3) &&
    linkAttackPower gain link == (if qualifies then 4 else 3) && linkAttackPower removed link == 3

#guard [([.talent .lightning], true), ([.talent .elemental], true),
  ([.talent .lightning, .talent .elemental], true), ([.talent .ice], false)].all fun (tags, qualifies) =>
    [false, true].all fun printed => ion tags printed qualifies == some true

end FabTest.LiveAttackBonuses

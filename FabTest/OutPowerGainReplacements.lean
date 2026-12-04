module

import FabCards.OUT
import FabTest.CruSimulationFixtures
meta import FabCards.OUT
meta import FabTest.CruSimulationFixtures

namespace FabTest.OutPowerGainReplacements

open Fab FabCards FabTest.CruSimulationFixtures

private def arrow := OUT.OUT_100_Y
private def bow := ARC.ARC_040
private def kickColors := [OUT.OUT_065_R, OUT.OUT_066_Y, OUT.OUT_067_B]
private def buffs : CardDef := {
  id := ⟨"Test Attack Reaction power gains"⟩
  front := {
    name := "Test Attack Reaction power gains"
    types := [.attackReaction]
    cost := some {}
    playEffect := some { body := .seqL [
      .grant (.obj .currentAttack) (.addPower (.const 1)) .thisChainLink,
      .grant (.obj .currentAttack) (.addPower (.const 2)) .thisChainLink,
      .grant (.obj .currentAttack) (.addPower (.const (-1))) .thisChainLink ] } } }

private def start : GameState :=
  let s : GameState := {
    config := .ccDuel, cards := ⟨[arrow, bow, buffs] ++ kickColors⟩, active := some payer,
    turn := 5, phase := .actionPhase, turnOrder := [payer, opponent], pending := [.priority payer 0] }
  ((s.setLife payer 30).setLife opponent 30).setPool payer { actionPoints := 2, resources := 0 }

private def act (kind : ActionKind) : Action := ⟨.player payer, kind⟩

private def bonuses (id : ObjId) : List ContinuousEffect :=
  [(1 : Int), 2, -1].zipIdx |>.map fun (amount, index) => {
    id := index + 1, source := ⟨0⟩, controller := payer, target := .obj id,
    op := .addPower amount, duration := .thisTurn, timestamp := ⟨index + 1⟩ }

private def faceUpArsenal : Option Bool := do
  let (s, card) ← placeCard start payer .arsenal arrow
  let counted := updateSingleObject s card (·.addCounterVal .plusOnePower 1)
  let modified := { counted with activeEffects := bonuses card }
  let setBase : ContinuousEffect := {
    id := 4, source := ⟨0⟩, controller := payer, target := .obj card,
    op := .setBasePower 4, duration := .thisTurn, timestamp := ⟨4⟩ }
  let flagged := { modified with activeEffects := setBase :: modified.activeEffects }
  let faceDown := updateSingleObject modified card (fun object => { object with faceDown := true })
  return arrow.wfBool && ((modified.characteristics card).bind (·.power)) == some (7 : Int) &&
    ((flagged.characteristics card).bind (·.basePower)) == some (4 : Int) &&
    ((flagged.characteristics card).bind (·.power)) == some (9 : Int) &&
    ((faceDown.characteristics card).map (·.powerGainBonus)) == some 0

private def reactionGains : Option Bool := do
  let (s, _) ← placeCard start payer .weapon bow
  let (s, card) ← placeCard s payer .arsenal arrow
  let (s, reaction) ← placeInHand s payer buffs
  let attacking ← runActions s (act (.playCard card) :: passBoth ++ passBoth)
  let defended ← runActions attacking (⟨.player opponent, .defendDone⟩ :: passBoth)
  let after ← runActions defended (act (.playCard reaction) :: passBoth)
  let link ← after.combat.bind CombatChain.activeLink?
  return link.powerBonus == 4 && linkAttackPower after link == 6

private def comboGain (kick : CardDef) (onCombo : Bool) : Option Bool := do
  let (s, card) ← placeCard start payer .arsenal kick
  let earlier : ChainLink := {
    linkId := ⟨1⟩, attacker := payer, defender := opponent,
    attackLki := { captureLki s card payer with
      name := if onCombo then "Twin Twisters" else "Different preceding attack", names := [] } }
  let working := { s with
    combat := some { step := .resolution, links := [earlier] }, activeEffects := bonuses card }
  let power ← (working.characteristics card).bind (·.power)
  return kick.wfBool && power == kick.front.power.getD 0 + (if onCombo then 4 else 2)

#guard faceUpArsenal == some true
#guard reactionGains == some true
#guard kickColors.all (fun card => comboGain card true == some true && comboGain card false == some true)

end FabTest.OutPowerGainReplacements

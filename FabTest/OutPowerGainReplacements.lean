module

import FabCards.OUT
import FabTest.CruSimulationFixtures
meta import FabCards.OUT
meta import FabTest.CruSimulationFixtures

namespace FabTest.OutPowerGainReplacements

open Fab FabCards FabTest.CruSimulationFixtures

private def arrow := OUT.OUT_100_Y
private def bow := ARC.ARC_040
private def comeToFight := ARC.ARC_203_R
private def twins := EVR.EVR_047_R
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
    config := .ccDuel, cards := ⟨[arrow, bow, buffs, comeToFight, twins] ++ kickColors⟩, active := some payer,
    turn := 5, phase := .actionPhase, turnOrder := [payer, opponent], pending := [.priority payer 0] }
  ((s.setLife payer 30).setLife opponent 30).setPool payer { actionPoints := 2, resources := 1 }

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

private def arrowStackGain : Option Bool := do
  let (s, _) ← placeCard start payer .weapon bow
  let (s, card) ← placeCard s payer .arsenal arrow
  let (s, preparation) ← placeInHand s payer comeToFight
  let ready ← runActions s (act (.playCard preparation) :: passBoth)
  let announced ← runActions ready [act (.playCard card)]
  let [layer] := announced.zone .stack | none
  let attacking ← runActions announced passBoth
  let link ← attacking.combat.bind CombatChain.activeLink?
  return (combatStatValues announced layer).1 == some (6, 2) && linkAttackPower attacking link == 6

private def kickStackGain : Option Bool := do
  let (s, first) ← placeInHand start payer twins
  let (s, second) ← placeInHand s payer OUT.OUT_065_R
  let defending ← runActions s
    ([act (.playCard first), act (.pickMode 0)] ++ passBoth ++ passBoth)
  let hit ← runActions defending (⟨.player opponent, .defendDone⟩ :: passBoth ++ passBoth)
  let triggered ← resolveSingleTrigger hit
  let ready ← runActions triggered passBoth
  let announced ← runActions ready [act (.playCard second)]
  let [layer] := announced.zone .stack | none
  let attacking ← runActions announced passBoth
  let link ← attacking.combat.bind CombatChain.activeLink?
  return (combatStatValues announced layer).1 == some (5, 3) && linkAttackPower attacking link == 5

private def kickContinuousHistory : Option Bool := do
  let kick := OUT.OUT_065_R
  let (s, card) ← placeCard start payer .arsenal kick
  let previousAttack (name : String) : CombatChain :=
    { step := .resolution, links := [{
      linkId := ⟨1⟩, attacker := payer, defender := opponent
      attackLki := { captureLki s card payer with name, names := [] } }] }
  let [old, new, _] := bonuses card | none
  let first := { old with op := .addPower 1 }
  let second := { new with op := .addPower 1 }
  let initial := { s with combat := some (previousAttack "Different attack") }
  let firstGain := recordCombatStatGain initial { initial with activeEffects := [first] } []
  let enabled := recordCombatStatGain firstGain
    { firstGain with combat := some (previousAttack "Twin Twisters") } []
  let secondGain := recordCombatStatGain enabled { enabled with activeEffects := [first, second] } []
  let disabled := recordCombatStatGain secondGain
    { secondGain with combat := some (previousAttack "Different attack") } []
  let expired := recordCombatStatGain disabled { disabled with activeEffects := [first] } []
  let returned := recordCombatStatGain expired { expired with activeEffects := [first, second] } []
  return ([firstGain, enabled, secondGain, disabled, expired, returned].map (objEffectivePower · card)) ==
    [some 4, some 4, some 6, some 6, some 4, some 5]

#guard faceUpArsenal == some true
#guard reactionGains == some true
#guard kickColors.all (fun card => comboGain card true == some true && comboGain card false == some true)
#guard arrowStackGain == some true
#guard kickStackGain == some true
#guard kickContinuousHistory == some true

end FabTest.OutPowerGainReplacements

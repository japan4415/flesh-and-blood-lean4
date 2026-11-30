module

import FabCards.MST
import FabCards.ROS
import FabCards.OMN
import FabCards.SUP
import FabCards.SEA
import FabCards.IAR
import FabTest.CruSimulationFixtures
meta import FabCards.MST
meta import FabCards.ROS
meta import FabCards.OMN
meta import FabCards.SUP
meta import FabCards.SEA
meta import FabCards.IAR
meta import FabTest.CruSimulationFixtures

namespace FabTest.MorePrintedAbilities

open Fab FabTest.CruSimulationFixtures

private def attack := FabCards.WTR.WTR_203_R

private def board (cards : List CardDef) : GameState :=
  let state : GameState :=
    { config := .ccDuel, cards := ⟨cards⟩, turn := 4, active := some payer
      phase := .actionPhase, turnOrder := [payer, opponent], pending := [.priority payer 0] }
  ((state.setLife payer 30).setLife opponent 30).setPool payer { actionPoints := 2, resources := 6 }

private def resolveOnlyTrigger (s : GameState) : Option GameState := do
  let [trigger] ← some s.pendingTriggers | none
  runActions s ([⟨.player payer, .pickTriggerStart payer⟩,
    ⟨.player trigger.controller, .pickTrigger trigger.id⟩] ++ passBoth)

private def play (s : GameState) (card : CardDef) (zone : ZoneKind := .hand) : Option GameState := do
  let (s, id) ← placeCard s payer zone card
  runActions s (⟨.player payer, .playCard id⟩ :: passBoth)

private def solitary (card : CardDef) (owner : PlayerId) : Option Bool := do
  let shield := FabCards.MON.MON_104
  let s := createTokens (board [card, shield]) owner shield.id 1
  let entered ← play s card
  if owner == payer then
    return entered.pendingTriggers.isEmpty && controlledPermanentCount entered payer shield.id == 1
  else
    let done ← resolveOnlyTrigger entered
    return controlledPermanentCount done payer shield.id == 1 &&
      controlledPermanentCount done opponent shield.id == 1

#guard [FabCards.MST.MST_149_R, FabCards.MST.MST_150_Y, FabCards.MST.MST_151_B].all fun card =>
  solitary card payer == some true && solitary card opponent == some true

private def solitude (card : CardDef) (another : Bool) : Option Bool := do
  let shield := FabCards.MON.MON_104
  let (s, id) ← placeCard (board [card, shield]) payer .permanent card
  let s := if another then createTokens s payer shield.id 1 else s
  let (waiting, _) ← (advance 64 { s with pending := [.startPhaseWork payer, .priority payer 0] } []).toOption
  if another then
    let done ← resolveOnlyTrigger waiting
    return (done.locate id).isNone && controlledPermanentCount done payer shield.id == 1
  else return waiting.pendingTriggers.isEmpty && (waiting.locate id).any Zone.isArena

#guard [FabCards.MST.MST_143_R, FabCards.MST.MST_144_Y, FabCards.MST.MST_145_B].all fun card =>
  solitude card false == some true && solitude card true == some true

private def sigil (card token : CardDef) : Option Bool := do
  let (s, id) ← placeCard (board [card, token]) payer .permanent card
  let (waiting, _) ← (advance 64 { s with pending := [.actionPhaseStart payer] } []).toOption
  let departed ← resolveOnlyTrigger waiting
  let done ← resolveOnlyTrigger departed
  return (departed.locate id).isNone && controlledPermanentCount departed payer token.id == 0 &&
    controlledPermanentCount done payer token.id == 1

#guard sigil FabCards.ROS.ROS_113_B FabCards.ELE.ELE_110 == some true
#guard sigil FabCards.ROS.ROS_210_B FabCards.DYN.DYN_244 == some true

private def wardAura (card token : CardDef) : Option Bool := do
  let (s, aura) ← placeCard (board [card, token]) payer .permanent card
  let (waiting, _) ← (advance 64 { s with
    pending := [.run opponent ⟨0⟩ false [] [.prim (.dealDamage .arcane (.seated payer) (.const 3))],
      .flushTriggers, .priority payer 0] } []).toOption
  let choice := (legalFrameActions waiting).find? fun action =>
    match action.kind with | .pickReplacement (some _) => true | _ => false
  let prevented ← match choice with
    | none => pure waiting
    | some chosen => runActions waiting [chosen]
  let done ← resolveOnlyTrigger prevented
  return (done.locate aura).isNone && (done.lifeOf payer == 29) &&
    controlledPermanentCount done payer token.id == 1

#guard wardAura FabCards.OMN.OMN_033_Y FabCards.OMN.OMN_203 == some true
#guard wardAura FabCards.OMN.OMN_035_Y FabCards.DYN.DYN_244 == some true

private def howl (card : CardDef) (six : Bool) : Option Bool := do
  let vigor := FabCards.TCC.TCC_107
  let pitch := { attack with front := { attack.front with power := some (if six then 6 else 5) } }
  let (s, _) ← placeCard (board [card, vigor, pitch]) payer .pitch pitch
  let around ← play s card
  if six then
    let done ← resolveOnlyTrigger around
    return controlledPermanentCount done payer vigor.id == 1
  else return around.pendingTriggers.isEmpty && controlledPermanentCount around payer vigor.id == 0

#guard [FabCards.SUP.SUP_155_R, FabCards.SUP.SUP_156_Y, FabCards.SUP.SUP_157_B].all fun card =>
  howl card false == some true && howl card true == some true

private def activate (card : CardDef) (slot : ZoneKind) (other : List CardDef := []) :
    Option GameState := do
  let (s, id) ← placeCard (board (card :: other)) payer slot card
  runActions s (⟨.player payer, .activateAbility id 0 none⟩ :: passBoth)

private def garland : Option Bool := do
  let done ← activate FabCards.SUP.SUP_212 .chest
  return (done.zone (.player payer .chest)).isEmpty && done.poolOf payer == { actionPoints := 2, resources := 7 }

#guard garland == some true

private def gloves : Option Bool := do
  let spent ← activate FabCards.SUP.SUP_213 .arms [attack]
  let ready ← play spent attack
  let link ← ready.combat.bind CombatChain.activeLink?
  return (spent.zone (.player payer .arms)).isEmpty &&
    (spent.poolOf payer).resources == 4 && linkAttackPower ready link == (attack.front.power.getD 0).toNat + 2

#guard gloves == some true

private def boots : Option Bool := do
  let action : CardDef :=
    { id := ⟨"quartermaster-test-action"⟩
      front := { name := "Action fixture", types := [.action], cost := some { actionPoints := 1 } } }
  let spent ← activate FabCards.SEA.SEA_185 .legs [action]
  let once ← play spent action
  let twice ← play once action
  return (spent.zone (.player payer .legs)).isEmpty && (spent.poolOf payer).resources == 4 &&
    (spent.poolOf payer).actionPoints == 2 && (once.poolOf payer).actionPoints == 2 &&
    (twice.poolOf payer).actionPoints == 1

#guard boots == some true

private def runeGrasp : Option Bool := do
  let equipment := FabCards.IAR.IAR_109
  let token := FabCards.ARC.ARC_112
  let (s, source) ← placeCard (board [equipment, token, attack]) payer .arms equipment
  let (s, peek) ← placeCard s payer .deck attack
  let choosing ← runActions s (⟨.player payer, .activateAbility source 0 none⟩ :: passBoth)
  let .chooseOpt _ id _ _ _ :: _ := choosing.pending | none
  let done ← runActions choosing [⟨.player payer, .optPick true⟩]
  return id == peek && controlledPermanentCount choosing payer token.id == 0 &&
    controlledPermanentCount done payer token.id == 1 && (done.poolOf payer).actionPoints == 2

#guard runeGrasp == some true

private def prep (card : CardDef) (bonus : Nat) (zone : ZoneKind) : Option Bool := do
  let top := FabCards.DYN.DYN_244
  let (s, peek) ← placeCard (board [card, top, attack]) payer .deck top
  let waiting ← play s card zone
  let .chooseOpt _ id _ _ _ :: _ := waiting.pending | none
  let opted ← runActions waiting [⟨.player payer, .optPick true⟩]
  let ready ← play opted attack
  let link ← ready.combat.bind CombatChain.activeLink?
  return id == peek && linkAttackPower ready link ==
    (attack.front.power.getD 0).toNat + (if zone == .arsenal then bonus else 0)

#guard [(FabCards.IAR.IAR_233_R, 3), (FabCards.IAR.IAR_234_Y, 2), (FabCards.IAR.IAR_235_B, 1)].all
  fun (card, bonus) => prep card bonus .arsenal == some true && prep card bonus .hand == some true

end FabTest.MorePrintedAbilities

module

import FabCards.MPG
import FabTest.CruSimulationFixtures
meta import FabCards.MPG
meta import FabTest.CruSimulationFixtures

namespace FabTest.SmashPalaceHeroes

open Fab FabCards FabTest.CruSimulationFixtures

private def block : CardDef :=
  { id := ⟨"palace fixture block"⟩, front := { name := "Block", types := [.block], defense := some 3 } }

private def strike : CardDef :=
  { id := ⟨"palace fixture strike"⟩
    front := {
      name := "Strike", types := [.action], subtypes := [.attack], power := some 6
      defense := some 3, cost := some { actionPoints := 1 } } }

private def knownEquipment : CardDef :=
  { id := ⟨"palace fixture equipment"⟩
    front := { name := "Helmet", types := [.equipment], subtypes := [.head], defense := some 1 } }

private def noDefenseEquipment : CardDef :=
  { id := ⟨"palace fixture clothing"⟩
    front := { name := "Boots", types := [.equipment], subtypes := [.legs], defense := some 0 } }

private def guardian : CardDef := { HVY.Meta.HVY_048_meta with id := ⟨"palace fixture guardian"⟩ }
private def assassin : CardDef := DYN.Meta.DYN_114_meta

private def board (players : List PlayerId) (cards : List CardDef) : GameState :=
  let config : GameConfig := if players.length > 2 then { format := .upf, mode := .upf players.length }
    else .ccDuel
  let s : GameState :=
    { config, cards := ⟨strike :: block :: guardian :: assassin :: knownEquipment :: noDefenseEquipment :: cards⟩
      turn := 4, active := some payer, phase := .actionPhase, turnOrder := players
      pending := [.priority payer 0] }
  (players.foldl (fun s p => s.setLife p 30) s).setPool payer { actionPoints := 1 }

private def crix (guardianTarget : Bool) : Option Bool := do
  let crix := MPG.SMP_004
  let surge := WTR.WTR_075
  let s := board [payer, opponent] [crix, surge]
  let (s, _) ← placeCard s payer .hero crix
  let (s, _) ← placeCard s opponent .hero (if guardianTarget then guardian else assassin)
  let (s, source) ← placeInHand s payer strike
  let (s, _) ← placeCard s payer .deck strike
  let (s, _) ← placeCard s opponent .deck block
  let waiting ← runActions s (⟨.player payer, .playCard source⟩ :: passBoth)
  let link ← waiting.combat.bind CombatChain.activeLink?
  let withSurge := createTokens waiting opponent surge.id 1
  let livePower := linkAttackPower waiting link == 6 && linkAttackPower withSurge link == 7
  if !guardianTarget then return livePower && waiting.pendingTriggers.isEmpty
  let [trigger] := waiting.pendingTriggers | none
  let stacked ← runActions waiting [⟨.player payer, .pickTriggerStart payer⟩, ⟨.player payer, .pickTrigger trigger.id⟩]
  let declared ← runActions stacked passBoth
  return livePower && controlledPermanentCount declared payer surge.id == 1 &&
    declared.clashesWonThisTurn.contains payer

private def reya : Option Bool := do
  let reya := MPG.SMP_005
  let gold := DYN.DYN_243
  let protector : PlayerId := ⟨2⟩
  let seats := [payer, opponent, protector]
  let passes : List Action := seats.map fun player => ⟨.player player, .pass⟩
  let (s, _) ← placeCard (board seats [reya, gold]) protector .hero reya
  let (s, gear) ← placeCard s protector .head knownEquipment
  let (s, boots) ← placeCard s protector .legs noDefenseEquipment
  let (s, attack) ← placeInHand s payer strike
  let (s, defender) ← placeInHand s protector block
  let (s, other) ← placeInHand s protector strike
  let first ← runActions s ([⟨.player payer, .playCard attack⟩, ⟨.player payer, .pickHeroTarget opponent⟩] ++
    passes ++ passes ++ [⟨.player opponent, .defendDone⟩])
  let protectWith (id : ObjId) : Action := ⟨.player protector, .defendCard id⟩
  let legal := legalActions first
  let guarded ← runActions first [protectWith defender, protectWith gear, ⟨.player protector, .defendDone⟩]
  let link ← guarded.combat.bind CombatChain.activeLink?
  let boost : ContinuousEffect :=
    { id := 1, source := gear, controller := protector, target := .obj boots
      op := .addDefense 1, duration := .thisTurn, timestamp := ⟨1⟩ }
  let stronger := { first with activeEffects := [boost], nextTimestamp := 2 }
  return legal.contains (protectWith defender) && legal.contains (protectWith gear) &&
    !legal.contains (protectWith other) && !legal.contains (protectWith boots) &&
    (legalActions stronger).contains (protectWith boots) &&
    linkTotalDefense guarded link == 4 &&
    guarded.pendingTriggers.countP (fun t =>
      t.controller == protector && t.effect == .prim (.createToken .controller gold.id 1)) == 2

#guard [MPG.SMP_004, MPG.SMP_005].all CardDef.wfBool
#guard crix true == some true
#guard crix false == some true
#guard reya == some true

private def matchFixer (repeatClash : Bool) : Option Bool := do
  let victor := MPG.SMP_006
  let gold := DYN.DYN_243
  let surge := WTR.WTR_075
  let across : PlayerId := ⟨2⟩
  let left : PlayerId := ⟨3⟩
  let seats := [payer, opponent, across, left]
  let passes : List Action := seats.map fun player => ⟨.player player, .pass⟩
  let s := board seats [victor, gold, surge, HVY.HVY_048]
  let (s, source) ← placeCard s payer .hero victor
  let (s, _) ← placeCard s opponent .hero guardian
  let (s, challenger) ← placeCard s across .hero guardian
  let (s, _) ← placeCard s left .hero (if repeatClash then HVY.HVY_048 else guardian)
  let (s, _) ← placeCard s across .deck block
  let (s, rigged) ← placeCard s across .deck strike
  let (s, _) ← placeCard s left .deck strike
  let ready := if repeatClash then createTokens s left gold.id 1 else s
  let activated ← runActions ready (⟨.player payer, .activateAbility source 0⟩ :: passes)
  let .chooseModal _ _ _ _ choices _ :: _ := activated.pending | none
  let mode ← choices.idxOf? (.grant (.player (.seated across)) (.nextClashRevealBonus 1 gold.id) .thisTurn)
  let prepared ← runActions activated [⟨.player payer, .pickMode mode⟩]
  let clash := Frame.run across challenger false [] [.prim (.clash (.seated left) (.winnerToken surge.id))]
  let (first, early) ← (advance 64 { prepared with pending := [clash, .flushTriggers, .priority payer 0] } []).toOption
  let (finished, events) ← if !repeatClash then some (first, early) else do
    let pay ← (legalActions first).find? fun action => match action.kind with
      | .pickMode n => n > 0
      | _ => false
    let paid ← runActions first [pay]
    let .chooseModal _ _ _ _ remaining _ :: _ := paid.pending | none
    let reorder ← remaining.findIdx? fun effect => match effect with
      | .seq (.cons (.prim (.putChosenDeckCardsOnBottom (.seated p) [id])) _) =>
        p == across && id == rigged
      | _ => false
    (step 64 paid ⟨.player left, .pickMode reorder⟩).toOption
  let winner := if repeatClash then left else across
  let collected ← if repeatClash then some finished else do
    let [reward] := finished.pendingTriggers | none
    runActions finished ([⟨.player payer, .pickTriggerStart payer⟩,
      ⟨.player payer, .pickTrigger reward.id⟩] ++ passes)
  let (second, eventsSecond) ← (advance 64 { collected with pending := [clash, .flushTriggers, .priority payer 0] } []).toOption
  return (prepared.obj? source).any (·.tapped) &&
    events.contains (.clashed across left (some winner)) &&
    (!repeatClash || !early.any (fun event => match event with | .clashed .. => true | _ => false)) &&
    controlledPermanentCount finished payer gold.id == 0 &&
    controlledPermanentCount collected payer gold.id == (if repeatClash then 0 else 1) &&
    controlledPermanentCount second payer gold.id == controlledPermanentCount collected payer gold.id &&
    eventsSecond.contains (.clashed across left (if repeatClash then some left else none))

private def spendGoldForAttack : Option Bool := do
  let victor := MPG.SMP_006
  let gold := DYN.DYN_243
  let (s, _) ← placeCard (board [payer, opponent] [victor, gold]) payer .hero victor
  let (s, attack) ← placeInHand s payer strike
  let s := createTokens s payer gold.id 3
  let triggered ← runActions s (⟨.player payer, .playCard attack⟩ :: passBoth)
  let [trigger] := triggered.pendingTriggers | none
  let waiting ← runActions triggered ([⟨.player payer, .pickTriggerStart payer⟩,
    ⟨.player payer, .pickTrigger trigger.id⟩] ++ passBoth)
  let paid ← runActions waiting [⟨.player payer, .pickMode 1⟩]
  let link ← paid.combat.bind CombatChain.activeLink?
  return controlledPermanentCount paid payer gold.id == 0 &&
    linkAttackPower paid link == 9 && linkHasKeyword paid link .dominate

#guard MPG.SMP_006.wfBool
#guard matchFixer false == some true
#guard matchFixer true == some true
#guard spendGoldForAttack == some true

end FabTest.SmashPalaceHeroes

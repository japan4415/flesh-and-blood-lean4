module

import FabCards.IAR
import FabCards.MON
import FabCards.SEA
import FabTest.CruSimulationFixtures
meta import FabCards.IAR
meta import FabCards.MON
meta import FabCards.SEA
meta import FabTest.CruSimulationFixtures

namespace FabTest.GateAndHandBanishSimulations

open Fab FabTest.CruSimulationFixtures

private def gate := FabCards.IAR.IAR_222
private def debt := FabCards.IAR.IAR_032_R
private def ordinary := FabCards.WTR.WTR_203_R

private def board (cards : List CardDef) : GameState :=
  let s : GameState :=
    { config := .ccDuel, cards := ⟨gate :: debt :: ordinary :: cards⟩, active := some payer, turn := 4
      phase := .actionPhase, turnOrder := [payer, opponent], pending := [.priority payer 0] }
  ((s.setLife payer 20).setLife opponent 20).setPool payer { resources := 5, actionPoints := 1 }

private def gateCount (s : GameState) : Nat := controlledPermanentCount s payer gate.id

private def fromGate (targetRemoved : Bool) : Option Bool := do
  let nonAction : CardDef :=
    { id := ⟨"banished-instant-fixture"⟩
      front := { name := "Banished instant", types := [.instant], keywords := [.bloodDebt] } }
  let s := createTokens (board [nonAction]) payer gate.id 1
  let [source] ← some (s.zone (.player payer .permanent)) | none
  let (s, valid) ← placeCard s payer .banished debt
  let (s, hidden) ← placeCard s payer .banished debt
  let s := updateSingleObject s hidden (fun obj => { obj with faceDown := true })
  let (s, other) ← placeCard s opponent .banished debt
  let (s, noDebt) ← placeCard s payer .banished ordinary
  let (s, wrongType) ← placeCard s payer .banished nonAction
  let activate (id : ObjId) : Action := ⟨.player payer, .activateAbility source 0 (some id)⟩
  let legal id := (legalActions s).contains (activate id)
  let (paid, events) ← (step 64 s (activate valid)).toOption
  let [layer] ← some (paid.zone .stack) | none
  let resolving ← if targetRemoved then
      (moveObj paid valid (.player payer .deck) .top false).map Prod.fst
    else some paid
  let resolved ← runActions resolving passBoth
  let finished := resolved.finishTurnEffects
  return legal valid && !legal hidden && !legal other && !legal noDebt && !legal wrongType &&
    events.contains (.targetedBanishedAction layer valid) && gateCount paid == 0 &&
    (paid.poolOf payer).resources == 4 && !canPlayFromBanished s payer valid &&
    canPlayFromBanished resolved payer valid == !targetRemoved &&
    !canPlayFromBanished resolved payer hidden && !canPlayFromBanished finished payer valid

#guard fromGate false == some true
#guard fromGate true == some true

private def handBanish (card : CardDef) (reward : GameState → Bool) : Option Bool := do
  let (s, id) ← placeInHand (board [card]) payer card
  let (paid, events) ← (step 64 s ⟨.player payer, .activateAbility id 0⟩).toOption
  let [banished] ← some (paid.zone (.player payer .banished)) | none
  let after ← runActions paid passBoth
  return events.contains (.banished payer banished false (some payer)) &&
    (paid.cardDefOf? banished).any (·.id == card.id) &&
    (paid.zone (.player payer .hand)).isEmpty &&
    (paid.zone (.player payer .graveyard)).isEmpty && reward after

#guard [FabCards.IAR.IAR_020_R, FabCards.IAR.IAR_021_Y, FabCards.IAR.IAR_022_B].all
  fun card => handBanish card (fun s => gateCount s == 1) == some true

#guard [FabCards.IAR.IAR_032_R, FabCards.IAR.IAR_033_Y, FabCards.IAR.IAR_034_B].all
  fun card => handBanish card (fun s => s.lifeOf payer == 21) == some true

#guard handBanish FabCards.IAR.IAR_005 (fun s => (s.poolOf payer).resources == 8) == some true

#guard handBanish FabCards.IAR.IAR_177_R (fun s => s.activeEffects.any (fun e =>
  match e.target, e.op with | .nextAttack _, .grantKeyword .overpower => true | _, _ => false)) == some true

#guard handBanish FabCards.IAR.IAR_165_Y (fun s => s.activeReplacements.any (fun e =>
  match e.action with | .shieldPrevent 4 none => true | _ => false)) == some true

private def pull (card top : CardDef) (expected : Nat) : Option Bool := do
  let (s, topId) ← placeCard (board [card, top]) payer .deck top
  let (ready, id) ← placeInHand s payer card
  let choosing ← runActions ready (⟨.player payer, .playCard id⟩ :: passBoth)
  let (resolved, _) ← (step 64 choosing ⟨.player payer, .optPick true⟩).toOption
  let [banished] ← some (resolved.zone (.player payer .banished)) | none
  return gateCount resolved == expected && (s.locate topId).isSome &&
    (resolved.zone (.player payer .deck)).isEmpty &&
    (resolved.cardDefOf? banished).any (·.id == top.id) && (resolved.poolOf payer).actionPoints == 1

#guard [(FabCards.IAR.IAR_212_R, ordinary),
        (FabCards.IAR.IAR_213_Y, FabCards.WTR.WTR_204_Y),
        (FabCards.IAR.IAR_214_B, FabCards.WTR.WTR_205_B)].all
  fun (card, top) => pull card top 1 == some true
#guard pull FabCards.IAR.IAR_214_B ordinary 0 == some true

private def rites : Option Bool := do
  let card := FabCards.IAR.IAR_181_B
  let (s, id) ← placeInHand (board [card]) payer card
  let resolved ← runActions s (⟨.player payer, .playCard id⟩ :: passBoth)
  return gateCount resolved == 1 && (resolved.poolOf payer).actionPoints == 1

#guard rites == some true

private def zombieDiscard (card : CardDef) : Option Bool := do
  let zombie : CardDef :=
    { id := ⟨"zombie-gate-fixture"⟩, front := { name := "Zombie fixture", types := [.action], subtypes := [.zombie] } }
  let (s, target) ← placeInHand (board [card, zombie]) payer zombie
  let (s, id) ← placeInHand s payer card
  let attacking ← runActions s (⟨.player payer, .playCard id⟩ :: passBoth)
  let [trigger] ← some attacking.pendingTriggers | none
  let choosing ← runActions attacking ([⟨.player payer, .pickTriggerStart payer⟩, ⟨.player payer, .pickTrigger trigger.id⟩] ++ passBoth)
  let resolved ← runActions choosing [⟨.player payer, .pickMay true⟩, ⟨.player payer, .pickDiscardCard target⟩]
  let declined ← runActions choosing [⟨.player payer, .pickMay false⟩]
  return gateCount resolved == 1 && gateCount declined == 0

#guard [FabCards.IAR.IAR_078_R, FabCards.IAR.IAR_079_Y, FabCards.IAR.IAR_080_B].all
  fun card => zombieDiscard card == some true


private def settleUntilGate : Nat → GameState → Option GameState
  | 0, _ => none
  | fuel + 1, s => do
    if gateCount s > 0 then some s else
      let action ← (legalFrameActions s).find? fun action =>
        match action.kind with
        | .pass | .defendDone => true
        | .pickTriggerStart start => start == payer
        | .pickTrigger .. => true
        | _ => false
      let next ← runActions s [action]
      settleUntilGate fuel next

private def shadowake (card : CardDef) : Option Bool := do
  let (s, cardId) ← placeCard (board [card]) payer .banished card
  let attack ← runActions s (⟨.player payer, .playCard cardId⟩ :: passBoth)
  let afterHit ← settleUntilGate 20 attack
  return gateCount attack == 0 && gateCount afterHit == 1 && afterHit.lifeOf opponent < 20

#guard [FabCards.IAR.IAR_135_R, FabCards.IAR.IAR_136_Y, FabCards.IAR.IAR_137_B].all
  fun card => shadowake card == some true

private def realms (card : CardDef) (bonus : Nat) : Option Bool := do
  let shadow : CardDef :=
    { id := ⟨"shadow-gate-fixture"⟩
      front :=
        { name := "Shadow fixture"
          types := [.action]
          subtypes := [.attack]
          supertypes := [.talent .shadow]
          power := some 3
          cost := some { actionPoints := 1 } } }
  let (s, source) ← placeInHand (board [card, shadow]) payer card
  let ready ← runActions s (⟨.player payer, .playCard source⟩ :: passBoth)
  let (s, attackId) ← placeInHand ready payer shadow
  let attacking ← runActions s (⟨.player payer, .playCard attackId⟩ :: passBoth)
  let link ← attacking.combat.bind CombatChain.activeLink?
  let finished ← settleUntilGate 20 attacking
  return linkAttackPower attacking link == 3 + bonus && gateCount attacking == 0 && gateCount finished == 1

#guard [(FabCards.IAR.IAR_215_R,4), (FabCards.IAR.IAR_216_Y,3), (FabCards.IAR.IAR_217_B,2)].all
  fun (card,n) => realms card n == some true


private def opener (fromBanished : Bool) : Option Bool := do
  let card := FabCards.IAR.IAR_178_R
  let (s, id) ← placeCard (board [card]) payer (if fromBanished then .banished else .hand) card
  let ready ← if !fromBanished then some s else do
    let gated := createTokens s payer gate.id 1
    let [source] ← some (gated.zone (.player payer .permanent)) | none
    runActions gated (⟨.player payer, .activateAbility source 0 (some id)⟩ :: passBoth)
  let attack ← runActions ready (⟨.player payer, .playCard id⟩ :: passBoth)
  let link ← attack.combat.bind CombatChain.activeLink?
  if fromBanished then
    let [trigger] ← some attack.pendingTriggers | none
    let resolved ← runActions attack
      ([⟨.player payer, .pickTriggerStart payer⟩, ⟨.player payer, .pickTrigger trigger.id⟩] ++ passBoth)
    return link.playedFromBanished && gateCount resolved == 1
  else return !link.playedFromBanished && attack.pendingTriggers.isEmpty && gateCount attack == 0

#guard opener true == some true
#guard opener false == some true

private def dam (card : CardDef) (shadowHero : Bool) : Option Bool := do
  let hero : CardDef :=
    { id := ⟨"gate-defending-hero-fixture"⟩
      front :=
        { name := "Attack hero"
          types := [.hero]
          supertypes := if shadowHero then [.talent .shadow] else []
          life := some 20 } }
  let (s, _) ← placeCard (board [card, hero]) payer .hero hero
  let (s, attack) ← placeInHand s payer ordinary
  let (s, block) ← placeInHand s opponent card
  let opened ← runActions s (⟨.player payer, .playCard attack⟩ :: (passBoth ++ passBoth))
  let defending ← runActions opened [⟨.player opponent, .defendCard block⟩, ⟨.player opponent, .defendDone⟩]
  if !shadowHero then return defending.pendingTriggers.isEmpty
  else
    let [trigger] ← some defending.pendingTriggers | none
    let resolved ← runActions defending
      ([⟨.player payer, .pickTriggerStart payer⟩, ⟨.player opponent, .pickTrigger trigger.id⟩] ++ passBoth)
    return controlledPermanentCount resolved opponent gate.id == 1

#guard [FabCards.IAR.IAR_218_R, FabCards.IAR.IAR_219_Y, FabCards.IAR.IAR_220_B].all
  fun card => dam card true == some true && dam card false == some true


private def singleTrigger (s : GameState) : Option GameState := do
  let [trigger] ← some s.pendingTriggers | none
  runActions s ([⟨.player payer, .pickTriggerStart payer⟩, ⟨.player trigger.controller, .pickTrigger trigger.id⟩] ++ passBoth)

private def beforeHit : Nat → GameState → Option GameState
  | 0, _ => none
  | fuel + 1, s => do
    if (s.combat.bind CombatChain.activeLink?).any (·.hit) then some s else
      let action ← (legalFrameActions s).find? fun a =>
        match a.kind with | .pass | .defendDone => true | _ => false
      beforeHit fuel (← runActions s [action])

private def namedSearch (card chosen : CardDef) (hitSearch : Bool) : Option Bool := do
  let (s, decoy) ← placeCard (board [card, chosen]) payer .deck ordinary
  let (s, correct) ← placeCard s payer .deck chosen
  let (s, source) ← placeInHand s payer card
  let attack ← runActions s (⟨.player payer, .playCard source⟩ :: passBoth)
  let opened ← singleTrigger attack
  let choosing ← if hitSearch then singleTrigger (← beforeHit 20 opened) else some opened
  let skipped ← runActions choosing [⟨.player payer, .pickMay false⟩]
  let searched ← runActions choosing [⟨.player payer, .pickMay true⟩]
  let picked ← runActions searched [⟨.player payer, .pickShuffleCard (some correct)⟩]
  let (resolved, events) ← (step 64 picked ⟨.player payer, .pickShuffleCard none⟩).toOption
  let destination := Zone.player payer (if hitSearch then .banished else .hand)
  let [found] ← some (resolved.zone destination) | none
  return gateCount opened == (if hitSearch then 1 else 0) &&
    !(legalFrameActions searched).contains ⟨.player payer, .pickShuffleCard (some decoy)⟩ &&
    (resolved.cardDefOf? found).any (·.id == chosen.id) &&
    events.contains (.revealed payer correct chosen.id) == !hitSearch &&
    skipped.zone (.player payer .deck) == [correct, decoy] &&
    resolved.zone (.player payer .deck) == [decoy]

#guard [FabCards.IAR.IAR_167_R, FabCards.IAR.IAR_168_Y, FabCards.IAR.IAR_169_B].all
  fun card => namedSearch card FabCards.IAR.Meta.IAR_209_R_meta true == some true
#guard [FabCards.SEA.SEA_220_R, FabCards.SEA.SEA_221_Y, FabCards.SEA.SEA_222_B].all
  fun card => namedSearch card FabCards.WTR.WTR_218_R false == some true

end FabTest.GateAndHandBanishSimulations

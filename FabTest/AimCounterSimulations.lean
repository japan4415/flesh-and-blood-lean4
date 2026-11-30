module

import FabCards.ARC
import FabCards.OUT
import FabTest.CruSimulationFixtures
meta import FabCards.ARC
meta import FabCards.OUT
meta import FabTest.CruSimulationFixtures

namespace FabTest.AimCounterSimulations

open Fab FabTest.CruSimulationFixtures

private def bow := FabCards.ARC.ARC_040
private def spare := FabCards.WTR.WTR_203_R
private def diseases := [FabCards.OUT.OUT_234, FabCards.OUT.OUT_235, FabCards.OUT.OUT_236]

private def board (cards : List CardDef) : GameState :=
  let initial : GameState :=
    { config := .ccDuel, cards := ⟨[bow, spare] ++ diseases ++ cards⟩, turn := 4, active := some payer
      turnOrder := [payer, opponent], phase := .actionPhase, pending := [.priority payer 0] }
  ((initial.setLife payer 30).setLife opponent 30).setPool payer { resources := 10, actionPoints := 1 }

private def counters (s : GameState) (id : ObjId) (kind : CounterKind := .aim) : Nat :=
  ((s.obj? id).map (·.counterCount kind)).getD 0

private def arrowAttack (card : CardDef) (bonus : Nat) (disease : Option CardId)
    (withAim : Bool) : Option Bool := do
  let (armed, _) ← placeCard (board [card]) payer .weapon bow
  let (loaded, id) ← placeCard armed payer .arsenal card
  let aimed := if withAim then updateSingleObject loaded id (·.addCounterVal .aim 2) else loaded
  let placed := updateSingleObject aimed id (·.addCounterVal .energy 1)
  let announced ← runActions placed [⟨.player payer, .playCard id⟩]
  let [stackId] ← some (announced.zone .stack) | none
  let opening ← runActions announced (passBoth ++ passBoth)
  let link ← opening.combat.bind CombatChain.activeLink?
  let attack ← link.attack
  let dealt ← runActions opening (⟨.player opponent, .defendDone⟩ :: (passBoth ++ passBoth))
  let afterHit ← if disease.isSome then do
      let [trigger] ← some dealt.pendingTriggers | none
      runActions dealt ([⟨.player payer, .pickTriggerStart payer⟩,
        ⟨.player payer, .pickTrigger trigger.id⟩] ++ passBoth)
    else some dealt
  let finished ← runActions afterHit passBoth
  let (buried, graveCard) ← moveObj opening attack (.player payer .graveyard)
  let aimedCount := if withAim then 2 else 0
  let expectedPower := (card.front.power.getD 0).toNat + (if withAim then bonus else 0)
  let tokens := (finished.zone (.player opponent .permanent)).filterMap (finished.cardDefOf? ·)
  return counters announced stackId == aimedCount && counters opening attack == aimedCount &&
    counters announced stackId .energy == 0 && counters buried graveCard == 0 &&
    linkAttackPower opening link == expectedPower && finished.lifeOf opponent == 30 - Int.ofNat expectedPower &&
    tokens.map (·.id) == disease.toList &&
    (finished.poolOf payer).actionPoints == (if card.front.keywords.contains .goAgain then 1 else 0)

#guard [
  ([FabCards.DYN.DYN_165_R, FabCards.DYN.DYN_166_Y, FabCards.DYN.DYN_167_B], 2, none),
  ([FabCards.OUT.OUT_115_R, FabCards.OUT.OUT_116_Y, FabCards.OUT.OUT_117_B], 1, none),
  ([FabCards.OUT.OUT_118_R, FabCards.OUT.OUT_119_Y, FabCards.OUT.OUT_120_B], 1, some FabCards.OUT.OUT_234.id),
  ([FabCards.OUT.OUT_124_R, FabCards.OUT.OUT_125_Y, FabCards.OUT.OUT_126_B], 1, some FabCards.OUT.OUT_236.id),
  ([FabCards.OUT.OUT_127_R, FabCards.OUT.OUT_128_Y, FabCards.OUT.OUT_129_B], 1, none),
  ([FabCards.OUT.OUT_136_R, FabCards.OUT.OUT_137_Y, FabCards.OUT.OUT_138_B], 1, some FabCards.OUT.OUT_235.id)].all
  fun (cards, bonus, disease) => cards.all fun card =>
    arrowAttack card bonus disease true == some true && arrowAttack card bonus disease false == some true

private def settleTrigger : Nat → GameState → Option GameState
  | 0, _ => none
  | fuel + 1, s => do
    let action := (legalFrameActions s).find? fun action =>
      match action.kind with
      | .pickTriggerStart player => player == payer
      | .pickTrigger .. => true
      | .pass => !(s.zone .stack).isEmpty
      | _ => false
    match action with
    | none => some s
    | some next => settleTrigger fuel (← runActions s [next])

private def resolveFocus (card : CardDef) (amount : Nat) (arrowTop : Bool) (occupied : Bool) : Option Bool := do
  let arrow := FabCards.DYN.DYN_165_R
  let (s, aura) ← placeCard (board [card, arrow]) payer .permanent card
  let top := if arrowTop then arrow else spare
  let s ← (List.range (amount-1)).foldlM (fun current _ =>
    (placeCard current payer .deck spare).map Prod.fst) s
  let (s, topId) ← placeCard s payer .deck top
  let (s, other) ← if occupied then placeCard s payer .arsenal spare else some (s, ⟨0⟩)
  let (triggered, _) ← (advance 64 { s with pending := [.startPhaseWork payer, .actionPhaseStart payer] } []).toOption
  let choosing ← settleTrigger 16 triggered
  let (finished, events) ← (List.range amount).foldlM (fun (waiting, events) index => do
    let .chooseOpt player id _ _ _ :: _ := waiting.pending | none
    if player != payer || (index == 0 && id != topId) then none else
      let (next, emitted) ← (step 64 waiting ⟨.player payer, .optPick (index == 0)⟩).toOption
      return (next, events ++ emitted)) (choosing, [])
  let loaded := arrowTop && !occupied
  let revealed := events.any fun
    | .revealed player id cardId => player == payer && id == topId && cardId == top.id
    | _ => false
  let arsenal := finished.zone (.player payer .arsenal)
  return (finished.locate aura).isNone && revealed &&
    (finished.zone (.player payer .deck)).length == amount - (if loaded then 1 else 0) &&
    (if loaded then arsenal.any (fun id => counters finished id == 1 &&
       (finished.obj? id).any (fun obj => !obj.faceDown) && (finished.cardDefOf? id).any (·.id == arrow.id))
     else arsenal == (if occupied then [other] else []))

#guard [(FabCards.DYN.DYN_159_R, 3), (FabCards.DYN.DYN_160_Y, 2), (FabCards.DYN.DYN_161_B, 1)].all
  fun (card, count) => resolveFocus card count true false == some true &&
    resolveFocus card count false false == some true && resolveFocus card count true true == some true

private def faceDownBoundary : Option Bool := do
  let arrow := FabCards.DYN.DYN_165_R
  let (s, id) ← placeCard (board [arrow]) payer .arsenal arrow
  let aimed := updateSingleObject s id (·.addCounterVal .aim 1)
  let (hidden, hiddenId) ← moveObj aimed id .stack .top true
  let (exiled, exileId) ← moveObj aimed id (.player payer .banished)
  return counters hidden hiddenId == 0 && counters exiled exileId == 0

#guard faceDownBoundary == some true

end FabTest.AimCounterSimulations

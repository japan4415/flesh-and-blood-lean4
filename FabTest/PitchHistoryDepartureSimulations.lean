module

import FabCards.DYN
import FabCards.HVY
import FabCards.MPG
import FabCards.MST
import FabCards.PEN
import FabCards.ROS
import FabCards.SEA
import FabTest.CruSimulationFixtures
meta import FabCards.DYN
meta import FabCards.HVY
meta import FabCards.MPG
meta import FabCards.MST
meta import FabCards.PEN
meta import FabCards.ROS
meta import FabCards.SEA
meta import FabTest.CruSimulationFixtures

namespace FabTest.PitchHistoryDepartureSimulations

open Fab FabCards FabTest.CruSimulationFixtures

private def blue : CardDef :=
  { id := ⟨"pitch-history-blue"⟩
    front := { name := "Fixture blue", supertypes := [.class_ .assassin], types := [.action],
               subtypes := [.attack], color := some .blue, pitch := some 3, power := some 6,
               cost := some { actionPoints := 1 } } }

private def red : CardDef :=
  { blue with id := ⟨"pitch-history-red"⟩
              front := { blue.front with color := some .red, pitch := some 1, power := some 5 } }

private def expensive : CardDef :=
  { id := ⟨"pitch-history-payment"⟩
    front := { name := "Fixture paid action", types := [.action],
               cost := some { actionPoints := 1, resources := 2 } } }

private def board (cards : List CardDef) : GameState :=
  let start : GameState := {
    config := .ccDuel, cards := ⟨[blue, red, expensive, DYN.DYN_243, DYN.DYN_244, HVY.HVY_240,
      TCC.TCC_105, TCC.TCC_107, MON.MON_104, PEN.PEN_120, WTR.WTR_075] ++ cards⟩,
    active := some payer, turn := 3, turnOrder := [payer, opponent],
    phase := .actionPhase, pending := [.priority payer 0] }
  ((start.setLife payer 25).setLife opponent 25).setPool payer { actionPoints := 2, resources := 10 }

private def cast (id : ObjId) : Action := ⟨.player payer, .playCard id⟩

private def resolveOne (state : GameState) : Option GameState := do
  let [trigger] ← some state.pendingTriggers | none
  runActions state ([⟨.player payer, .pickTriggerStart payer⟩,
    ⟨.player payer, .pickTrigger trigger.id⟩] ++ passBoth)

private def pitchAndRemove (state : GameState) (who : PlayerId) (pitch : CardDef) : Option GameState := do
  let (hand, id) ← placeInHand state who pitch
  let (pitched, actual, _) ← pitchOne hand who id
  let (moved, _) ← moveObj pitched actual (.player who .banished)
  pure moved

private def bear (card : CardDef) : Option Bool := do
  let (ready, id) ← placeInHand (board [card, PEN.PEN_004]) payer card
  let (ready, equipment) ← placeCard ready payer .arms PEN.PEN_004
  let redPaid ← pitchAndRemove ready payer red
  let opponentPaid ← pitchAndRemove redPaid opponent blue
  let ownPaid ← pitchAndRemove opponentPaid payer blue
  let shield (s : GameState) :=
    (s.characteristics equipment).any (fun ch => ch.keywords.contains (.spellvoid 3))
  return !canPlayCard ready payer id && !canPlayCard redPaid payer id && !shield ready &&
    !canPlayCard opponentPaid payer id && !shield opponentPaid &&
    canPlayCard ownPaid payer id && shield ownPaid && (ownPaid.zone (.player payer .pitch)).isEmpty

#guard [PEN.PEN_012_R, PEN.PEN_013_Y, PEN.PEN_014_B].all fun card => bear card == some true

private def shelter (card : CardDef) (amount : Nat) : Option Bool := do
  let (ready, shroud) ← placeCard (board [card]) payer .permanent card
  let wrong ← pitchAndRemove ready opponent blue
  let paid ← pitchAndRemove wrong payer blue
  let wards (s : GameState) := (activeDamageReplacements s payer).filterMap fun replace =>
    match replace.source, replace.action with
    | source, .wardPrevent n => if source == shroud then some n else none
    | _, _ => none
  return wards ready == [1] && wards wrong == [1] && wards paid == [amount]

#guard [(MST.MST_037_R,4), (MST.MST_038_Y,3), (MST.MST_039_B,2)].all fun (card, amount) =>
  shelter card amount == some true

private def reaction (card reward : CardDef) (qualify : Bool) : Option Bool := do
  let (ready, attack) ← placeInHand (board [card, reward]) payer blue
  let (ready, effect) ← placeInHand ready payer card
  let prepared ← pitchAndRemove ready (if qualify then payer else opponent) blue
  let defending ← runActions prepared (cast attack :: (passBoth ++ passBoth))
  let openReaction ← runActions defending (⟨.player opponent, .defendDone⟩ :: passBoth)
  let done ← runActions openReaction (cast effect :: passBoth)
  return ((done.zone (.player payer .hand)).countP fun id =>
    (done.cardDefOf? id).any (·.id == reward.id)) == if qualify then 1 else 0

#guard [MST.MST_014_R, MST.MST_015_Y, MST.MST_016_B].all fun card => reaction card MST.MST_024 true == some true
#guard [MST.MST_020_R, MST.MST_021_Y, MST.MST_022_B].all fun card => reaction card MST.MST_023 true == some true
#guard reaction MST.MST_014_R MST.MST_024 false == some true

private def departed (card token : CardDef) (history destroy expect : Bool) : Option Bool := do
  let zone : ZoneKind :=
    if card.front.hasSubtype .head then .head else if card.front.hasSubtype .chest then .chest
    else if card.front.hasSubtype .arms then .arms else if card.front.hasSubtype .legs then .legs
    else .permanent
  let (ready, id) ← placeCard (board [card]) payer zone card
  let ready ← if history then pitchAndRemove ready payer blue else some ready
  let effect := if destroy then Prim.destroy (.declared id)
    else .moveCard (.declared id) .hand .top false
  let (waiting, _) ← (advance 64 { ready with pending := [
    .run payer id false [] [.prim effect], .flushTriggers, .priority payer 0] } []).toOption
  let done ← if waiting.pendingTriggers.isEmpty then some waiting else resolveOne waiting
  return (done.locate id).isNone && controlledPermanentCount done payer token.id == (if expect then 1 else 0)

#guard departed DYN.DYN_214 MON.MON_104 false true true == some true
#guard departed PEN.PEN_107 PEN.PEN_120 false true true == some true
#guard [(PEN.PEN_123,DYN.DYN_244), (PEN.PEN_124,TCC.TCC_107),
        (PEN.PEN_125,TCC.TCC_105), (PEN.PEN_126,HVY.HVY_240)].all fun (card, token) =>
  departed card token false true true == some true
#guard [MST.MST_040_R, MST.MST_041_Y, MST.MST_042_B].all fun card =>
  departed card MON.MON_104 true false true == some true
#guard departed MST.MST_040_R MON.MON_104 false true false == some true

private def specialPitch (card : CardDef) (gold : Bool) : Option Bool := do
  let empty := (board [card]).setPool payer { actionPoints := 1 }
  let (hand, action) ← placeInHand empty payer expensive
  let (hand, gem) ← placeInHand hand payer card
  let paid ← runActions hand [cast action, ⟨.player payer, .pitchCard gem⟩]
  let settled ← resolveOne paid
  return if gold then controlledPermanentCount settled payer DYN.DYN_243.id == 1
    else settled.activeReplacements.any (fun effect => effect.action == .ampDamage 1)

#guard specialPitch SEA.SEA_000_Y true == some true
#guard specialPitch ROS.ROS_000_B false == some true

private def selfDiscard : Option Bool := do
  let card := SEA.SEA_215_Y
  let (ready, id) ← placeInHand (board [card]) payer card
  let (discarded, _, events) ← discardOne ready payer id
  let queued := queueRuleEventTriggers discarded events (before := some ready)
  let (waiting, _) ← (advance 64 { queued with pending := [.flushTriggers, .priority payer 0] } []).toOption
  let done ← resolveOne waiting
  return controlledPermanentCount done payer DYN.DYN_243.id == 1

#guard selfDiscard == some true

private def optionalGold : Option Bool := do
  let card := HVY.HVY_238_Y
  let (ready, first) ← placeInHand (board [card]) payer card
  let (ready, second) ← placeInHand ready payer card
  let first ← runActions ready (cast first :: passBoth)
  let second ← runActions first (cast second :: passBoth)
  return controlledPermanentCount first payer DYN.DYN_243.id == 1 &&
    controlledPermanentCount second payer DYN.DYN_243.id == 1

#guard optionalGold == some true

private def liveDefense : Option Bool := do
  let card := MPG.MPG_012
  let (ready, id) ← placeCard (board [card]) payer .weapon card
  let enhanced := createTokens ready payer WTR.WTR_075.id 1
  let defense (s : GameState) := (s.characteristics id).bind DerivedChars.defense
  return defense enhanced == (defense ready).map (· + 2)

#guard liveDefense == some true

end FabTest.PitchHistoryDepartureSimulations

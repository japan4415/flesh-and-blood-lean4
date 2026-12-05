module

import FabCards.ARD.AAZ
import FabCards.DYN
import FabCards.OUT
import FabTest.CruSimulationFixtures
meta import FabCards.ARD.AAZ
meta import FabCards.DYN
meta import FabCards.OUT
meta import FabTest.CruSimulationFixtures

namespace FabTest.ArsenalAimSimulations

open Fab FabCards FabTest.CruSimulationFixtures

private def bow := DYN.DYN_151
private def castaway := OUT.OUT_093
private def quiver := OUT.OUT_097
private def arrow := DYN.DYN_165_R
private def spare := WTR.WTR_203_R
private def heavyWeapon := WTR.WTR_040

private def board (cards : List CardDef := []) : GameState :=
  let initial : GameState := {
    config := .ccDuel, cards := ⟨[bow, castaway, quiver, arrow, spare, heavyWeapon] ++ cards⟩,
    turn := 4, active := some payer, turnOrder := [payer, opponent], phase := .actionPhase,
    pending := [.priority payer 0] }
  ((initial.setLife payer 30).setLife opponent 30).setPool payer { resources := 8, actionPoints := 3 }

private def act (kind : ActionKind) : Action := ⟨.player payer, kind⟩
private def aim (state : GameState) (id : ObjId) : Nat :=
  ((state.obj? id).map (·.counterCount .aim)).getD 0

private def sharpShooters := FabCards.ARD.AAZ.AAZ_006

private def loadArrowWithAim : Option Bool := do
  let (s, shooters) ← placeCard (board [sharpShooters]) payer .permanent sharpShooters
  let (s, arrowId) ← placeInHand s payer arrow
  let activated ← runActions s (act (.activateAbility shooters 0) :: passBoth)
  let (chosen, _) ← (step 64 activated (act (.pickShuffleCard (some arrowId)))).toOption
  let (confirmed, _) ← (step 64 chosen (act (.pickShuffleCard none))).toOption
  let (done, _) ← (step 64 confirmed ⟨.player payer, .pass⟩).toOption
  let arsenal := done.zone (.player payer .arsenal)
  return arsenal.length == 1 && aim done (arsenal.head?.getD ⟨0⟩) == 1 &&
    (done.zone (.player payer .permanent)).isEmpty

#guard loadArrowWithAim == some true

private def verifyQuiverLoadout (quiverFirst : Bool) : Option Bool := do
  let s := { board with pending := [.chooseLoadout payer] }
  let (s, bowId) ← placeCard s payer .inventory bow
  let (s, quiverId) ← placeCard s payer .inventory quiver
  let (s, spareQuiver) ← placeCard s payer .inventory quiver
  let (s, heavy) ← placeCard s payer .inventory heavyWeapon
  let order := if quiverFirst then [quiverId, bowId] else [bowId, quiverId]
  let equipped ← runActions s (order.map (act ∘ ActionKind.loadoutEquip))
  return (equipped.zone (.player payer .weapon)).length == 2 &&
    (loadoutEquipDest? equipped payer spareQuiver).isNone &&
    (loadoutEquipDest? equipped payer heavy).isNone &&
    decide (WeaponsValid s.cards [bow.id, quiver.id]) &&
    !decide (WeaponsValid s.cards [quiver.id, quiver.id]) &&
    !decide (WeaponsValid s.cards [heavyWeapon.id, quiver.id])

#guard [false, true].all fun first => verifyQuiverLoadout first == some true

private def turnStoredArrow (accept isArrow : Bool) : Option Bool := do
  let (s, bowId) ← placeCard board payer .weapon castaway
  let (s, _) ← placeCard s payer .weapon quiver
  let record := if isArrow then arrow else spare
  let (s, id) ← placeCard s payer .arsenal record
  let s := updateSingleObject s id (fun object => { object with faceDown := true })
  let load := act (.activateAbility bowId 0)
  let turn := act (.activateAbility bowId 1)
  let afterLoad ← runActions s (load :: passBoth)
  let choosing ← runActions afterLoad (turn :: passBoth)
  let (done, events) ← if isArrow then (step 64 choosing (act (.pickMode (if accept then 1 else 0)))).toOption
    else some (choosing, [])
  let exposed := accept && isArrow
  return (legalActions afterLoad).contains turn && !(legalActions done).contains load &&
    !(legalActions done).contains turn && done.locate id == some (.player payer .arsenal) &&
    (done.obj? id).any (fun object => object.faceDown == !exposed) &&
    aim done id == (if exposed then 1 else 0) && done.pendingTriggers.isEmpty &&
    events.contains (.madePublic payer id record.id) == exposed &&
    !events.any (fun | .moved .. | .revealed .. => true | _ => false) &&
    (done.poolOf payer).resources == 6

#guard [false, true].all fun accept => [false, true].all fun isArrow =>
  turnStoredArrow accept isArrow == some true

private def loadFromHandWithCastaway : Option Bool := do
  let (s, bowId) ← placeCard board payer .weapon castaway
  let (s, id) ← placeInHand s payer arrow
  let (s, wrong) ← placeInHand s payer spare
  let offered ← runActions s (act (.activateAbility bowId 0) :: passBoth)
  let done ← runActions offered [act (.pickShuffleCard (some id)), act (.pickShuffleCard none)]
  let [loaded] := done.zone (.player payer .arsenal) | none
  return !(legalActions offered).contains (act (.pickShuffleCard (some wrong))) &&
    (done.obj? loaded).any (!·.faceDown) && (done.cardDefOf? loaded).any (·.id == arrow.id) &&
    aim done loaded == 0

#guard loadFromHandWithCastaway == some true

private def loadWithSandscour (pick : Option Bool) (accept : Bool) (occupied : Bool := false) : Option Bool := do
  let (s, bowId) ← placeCard board payer .weapon bow
  let (s, quiverId) ← placeCard s payer .weapon quiver
  let (s, top) ← placeCard s payer .deck arrow
  let (s, hand) ← placeInHand s payer arrow
  let (s, other) ← if occupied then placeCard s payer .arsenal spare else some (s, ⟨0⟩)
  let activate := act (.activateAbility bowId 0)
  let choosing ← runActions s (activate :: passBoth)
  let .chooseShuffleCards player remaining candidates _ _ (some view) :: _ := choosing.pending | none
  let expected := if occupied then [] else [hand, top]
  let selections := pick.toList.map fun fromDeck => act (.pickShuffleCard (some (if fromDeck then top else hand)))
  let loaded ← runActions choosing (selections ++ [act (.pickShuffleCard none)])
  let fromDeck := pick == some true
  let done ← if fromDeck then do
    let bowTrigger ← loaded.pendingTriggers.find? (·.source == bowId)
    let quiverTrigger ← loaded.pendingTriggers.find? (·.source == quiverId)
    runActions loaded ([act (.pickTriggerStart payer), act (.pickTrigger bowTrigger.id),
      act (.pickTrigger quiverTrigger.id)] ++ passBoth ++ [act (.pickMay accept)] ++ passBoth)
    else some loaded
  let arrows := done.zone (.player payer .arsenal)
  let result := if occupied then arrows == [other] else
    match pick, arrows with
    | none, [] => true
    | some _, [id] => (done.obj? id).any (!·.faceDown) &&
        (done.cardDefOf? id).any (·.id == arrow.id) &&
        aim done id == (if fromDeck then (if accept then 2 else 1) else 0)
    | _, _ => false
  return player == payer && candidates == expected && view.viewedCards == some [top] &&
    remaining == (if occupied then 0 else 1) &&
    (done.zone (.player payer .deck)).length == (if fromDeck then 0 else 1) &&
    (done.zone (.player payer .hand)).length == (if pick == some false then 0 else 1) &&
    (done.poolOf payer).resources == (if fromDeck && accept then 6 else 7) &&
    (done.poolOf payer).actionPoints == 3 && !(legalActions done).contains activate &&
    loaded.pendingTriggers.length == (if fromDeck then 2 else 0) && result

#guard [false, true].all fun accept => [none, some false, some true].all fun pick =>
  loadWithSandscour pick accept == some true

#guard loadWithSandscour none false true == some true

private def pointTheTip (card : CardDef) (bonus : Int) : Option Bool := do
  let (s, _) ← placeCard (board [card]) payer .weapon bow
  let (s, tip) ← placeInHand s payer card
  let (s, theirs) ← placeCard s opponent .arsenal arrow
  let (s, other) ← placeCard s opponent .hand spare
  let (invalid, _) ← placeCard s payer .arsenal spare
  let (s, id) ← placeCard s payer .arsenal arrow
  let hidden := updateSingleObject s id (fun object => { object with faceDown := true })
  let played := act (.playCard tip)
  let declared ← runActions s [played]
  let choice := act (.pickObjectTarget id)
  let aimed ← runActions declared (choice :: passBoth)
  let playedArrow ← runActions aimed (act (.playCard id) :: passBoth ++ passBoth)
  let link ← playedArrow.combat.bind CombatChain.activeLink?
  let attacking ← link.attack
  return !(legalActions hidden).contains played && !(legalActions invalid).contains played &&
    (legalActions declared).contains choice &&
    !(legalActions declared).contains (act (.pickObjectTarget theirs)) &&
    !(legalActions declared).contains (act (.pickObjectTarget other)) &&
    aim aimed id == 1 && aim playedArrow attacking == 1 &&
    (aimed.poolOf payer).actionPoints == 3 && linkAttackPower playedArrow link == 5 + bonus

#guard [(DYN.DYN_168_R, 3), (DYN.DYN_169_Y, 2), (DYN.DYN_170_B, 1)].all
  fun (card, bonus) => card.front.wfBool && pointTheTip card bonus == some true

#guard [bow, castaway, quiver].all (·.front.wfBool)

end FabTest.ArsenalAimSimulations

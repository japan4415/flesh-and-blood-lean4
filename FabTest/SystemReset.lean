module

import FabCards.EVO
import FabTest.CruSimulationFixtures
meta import FabCards.EVO
meta import FabTest.CruSimulationFixtures

namespace FabTest.SystemReset

open Fab FabCards FabTest.CruSimulationFixtures

private def reset := EVO.EVO_145_Y

private def item (name : String) (cost : Option Nat) (token : Bool := false) : CardDef := {
  id := ⟨"System Reset fixture " ++ name⟩
  front := {
    name, types := [if token then .token else .action], subtypes := [.item],
    supertypes := [.class_ .mechanologist], cost := cost.map (fun resources => { resources }),
    entryCounters := [(.steam, 2)] } }

private def cheap := item "Zero" (some 0)
private def stolen := item "One" (some 1)
private def token := item "Costed Token" (some 0) true
private def noCost := item "No Cost" none true
private def expensive := item "Two" (some 2)

private def act (kind : ActionKind) : Action := ⟨.player payer, kind⟩

private def fixture : Option (GameState × ObjId × ObjId × ObjId × ObjId × ObjId × ObjId) := do
  let state : GameState := {
    config := .ccDuel, cards := ⟨[reset, cheap, stolen, token, noCost, expensive]⟩,
    turn := 3, active := some payer, phase := .actionPhase, turnOrder := [payer, opponent],
    pending := [.priority payer 0] }
  let s := ((state.setLife payer 30).setLife opponent 30).setPool payer { resources := 5, actionPoints := 1 }
  let (s, cast) ← placeInHand s payer reset
  let (s, ours) ← placeCard s payer .permanent cheap
  let (s, taken) ← placeCard s opponent .permanent stolen
  let (s, higher) ← placeCard s payer .permanent expensive
  let s := updateSingleObject s taken (fun o => { o.addCounterVal .steam 9 with controller := payer })
  let (s, tokenId) ← addObject s (.player payer .permanent)
    { kind := .token token.id, owner := payer, controller := payer, timestamp := ⟨0⟩ }
  let (s, unpriced) ← addObject s (.player payer .permanent)
    { kind := .token noCost.id, owner := payer, controller := payer, timestamp := ⟨0⟩ }
  return (s, cast, ours, taken, tokenId, unpriced, higher)

private def pickItem (s : GameState) (target : ObjId) : Option (GameState × List Event) := do
  let .chooseModal _ _ _ _ choices _ :: _ := s.pending | none
  let i ← choices.findIdx? fun
    | .prim (.banishedCardEffect (.resetItems (.select selected))) => selected.getLast? == some target
    | _ => false
  (step 64 s (act (.pickMode i))).toOption

private def exactOrder : Option Bool := do
  let (s, cast, ours, taken, tokenId, unpriced, higher) ← fixture
  let theyOwn := (s.obj? taken).bind (·.kind.phys?)
  let paid ← runActions s ([act (.playCard cast), act (.pickVariableResources (some 5))] ++ passBoth)
  let (choosing, _) ← pickItem paid taken
  let (banished, events) ← pickItem choosing tokenId
  let banishingOrder := events.filterMap fun
    | .moved old _ _ (.player _ .banished) => some old
    | _ => none
  let oursToReturn := (banished.zone (.player payer .banished)).filter fun id =>
    (banished.obj? id).any (·.kind.isCard)
  let [ourBanished] := oursToReturn | none
  let [theirBanished] := banished.zone (.player opponent .banished) | none
  let .chooseModal _ _ _ _ options _ :: _ := banished.pending | none
  let mode ← options.findIdx? fun
    | .seq (.cons (.prim (.putCrankPermanent id _ _ _)) _) => id == ourBanished
    | _ => false
  let (finished, returning) ← (step 64 banished (act (.pickMode mode))).toOption
  let returningOrder := returning.filterMap fun
    | .moved old _ (.player _ .banished) (.player _ .permanent) => some old
    | _ => none
  let [returned] := finished.zone (.player opponent .permanent) | none
  return reset.wfBool && banishingOrder == [taken, tokenId, ours] &&
    returningOrder == [ourBanished, theirBanished] &&
    (finished.obj? returned).any (fun obj =>
      obj.owner == opponent && obj.controller == opponent && obj.kind.phys? == theyOwn && obj.counterCount .steam == 2) &&
    finished.locate taken == none && finished.locate unpriced == some (.player payer .permanent) &&
    finished.locate higher == some (.player payer .permanent) &&
    (finished.zone (.player payer .banished)).isEmpty && (finished.zone (.player opponent .banished)).isEmpty

private def zero : Option Bool := do
  let (s, cast, ours, taken, tokenId, _, _) ← fixture
  let done ← runActions s ([act (.playCard cast), act (.pickVariableResources (some 0))] ++ passBoth)
  return [ours, taken, tokenId].all (fun id => done.locate id == s.locate id) && (done.poolOf payer).resources == 5

#guard exactOrder == some true
#guard zero == some true

end FabTest.SystemReset

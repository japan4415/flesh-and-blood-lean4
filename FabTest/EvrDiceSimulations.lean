module

import FabTest.CruSimulationFixtures
import FabCards.ThroughEvr
meta import FabTest.CruSimulationFixtures
meta import FabCards.ThroughEvr

namespace FabTest.EvrDiceSimulations

open Fab FabTest.CruSimulationFixtures

private def played (count : Nat) : Option GameState := do
  let card ← FabCards.throughEvrDB.find? ⟨"EVR_003_B"⟩
  let board : GameState :=
    { config := GameConfig.ccDuel, cards := ⟨[card]⟩, turn := 3, active := some payer
      turnOrder := [payer, opponent], phase := .actionPhase, pending := [.priority payer 0] }
  let start := ((board.setLife payer 30).setLife opponent 30).setPool payer { actionPoints := 1 }
  (List.replicate count card).foldlM (fun state c => do
    let (withCard, id) ← placeInHand state payer c
    runActions withCard (⟨.player payer, .playCard id⟩ :: passBoth)) start

private def roll (state : GameState) (roller : PlayerId) (samples : List Nat) : Option (Bool × Nat × Nat) := do
  let origin := ObjId.mk 0
  let bindVar := VarId.mk 0
  let effect := Effect.rollDie6 bindVar
    (.cons 5 6 (.prim (.gainAP .controller (.const 1))) .nil)
    (.prim (.gainResource .controller (.varVal bindVar)))
  let (waiting, _) ← (advance 64 { state with pending := [.run roller origin false [] [effect]] } []).toOption
  let result ← runActions waiting (samples.map (fun n => ⟨.chance, .die6Roll n⟩))
  let pending := result.pending.any (fun frame => match frame with | .chanceDie6 .. => true | _ => false)
  return (pending, (result.poolOf roller).resources, (result.poolOf roller).actionPoints)

-- EVR003 stacks by adding one roll per copy. Only the retained value
-- reaches the original branch and continuation.
private def readyToRoll : Option Bool := do
  let normal ← played 0
  let enhanced ← played 1
  let doubled ← played 2
  let a ← roll normal payer [3]
  let b ← roll enhanced payer [2]
  let c ← roll enhanced payer [5, 2]
  let d ← roll enhanced payer [2, 5]
  let e ← roll doubled payer [2, 5, 6]
  let tied ← roll doubled payer [4, 4, 1]
  let other ← roll doubled opponent [2]
  let expired ← roll doubled.finishTurnEffects payer [2]
  return a == (false, 3, 1) && b == (true, 0, 1) &&
    c == (false, 5, 2) && d == c && e == (false, 6, 2) && tied == (false, 4, 1) &&
    other == (false, 2, 0) && expired == (false, 2, 1)

#guard readyToRoll == some true

private def scabskinRoll (extra : Nat) (ownGloves : Bool) (redirectDestroyed : Bool := false) :
    Option (GameState × Option ObjId × ObjId) := do
  let start ← played extra
  let original := FabCards.CRU.CRU_179
  let gloves := if redirectDestroyed then
    { original with front := { original.front with
      abilities := original.front.abilities ++ FabCards.WTR.WTR_164_R.front.abilities } }
    else original
  let leathers := FabCards.WTR.WTR_004
  let board := { start with cards := ⟨leathers :: gloves :: start.cards.cards⟩ }
  let (equipped, leathersId) ← placeCard board payer .legs leathers
  let (opposed, opposingGloves) ← placeCard equipped opponent .arms gloves
  let (ready, controllerGloves) ← if ownGloves then do
    let (next, id) ← placeCard opposed payer .arms gloves
    some (next, some id)
    else some (opposed, none)
  let waiting ← runActions ready (⟨.player payer, .activateAbility leathersId 0 none⟩ :: passBoth)
  return (waiting, controllerGloves, opposingGloves)

private def feedDice (s : GameState) (faces : List Nat) : Option GameState :=
  runActions s (faces.map fun face => ⟨.chance, .die6Roll face⟩)

private def glovesChoice (reroll : Bool) : Option Bool := do
  let (waiting, _, gloves) ← scabskinRoll 2 false
  let partialBatch ← feedDice waiting [6, 5]
  let offered ← feedDice partialBatch [2]
  let .chooseDieReroll owner batch faces sources [] :: _ := offered.pending | none
  let accept : Action := ⟨.player opponent, .pickReplacement (some gloves.n)⟩
  let keep : Action := ⟨.player opponent, .pickReplacement none⟩
  let (answered, events) ← (step 64 offered (if reroll then accept else keep)).toOption
  let final ← if reroll then feedDice answered [1, 2, 3] else some answered
  let reduced ← if reroll then feedDice answered [1, 2] else some answered
  let stillRolling := match reduced.pending with
    | .chanceDie6 roll 0 [2, 1] (some []) :: _ => roll.controller == payer
    | _ => false
  return owner == opponent && batch.controller == payer && faces == [6, 5, 2] && sources == [gloves] &&
    legalFrameActions partialBatch == [] && legalFrameActions offered == [accept, keep] &&
    (offered.poolOf payer).actionPoints == 0 && offered.zone .stack == waiting.zone .stack &&
    (runActions offered [⟨.player payer, .pickReplacement (some gloves.n)⟩]).isNone &&
    (runActions offered [⟨.player opponent, .pickReplacement (some offered.nextId)⟩]).isNone &&
    (feedDice offered [4]).isNone &&
    events.contains (.destroyed gloves) == reroll && stillRolling == reroll &&
    (final.zone (.player opponent .arms)).isEmpty == reroll &&
    (final.zone (.player opponent .graveyard)).length == (if reroll then 1 else 0) &&
    (final.poolOf payer).actionPoints == (if reroll then 1 else 3) &&
    final.zone .stack == []

#guard glovesChoice false == some true
#guard glovesChoice true == some true

private def twoGlovesReroll : Option Bool := do
  let (waiting, own, other) ← scabskinRoll 0 true
  let own ← own
  let ordering ← feedDice waiting [2]
  let .chooseDieRerollStart tp _ original _ :: _ := ordering.pending | none
  let first ← runActions ordering [⟨.player payer, .pickTriggerStart opponent⟩]
  let .chooseDieReroll firstController _ seen [_] _ :: _ := first.pending | none
  let firstPaid ← runActions first [⟨.player opponent, .pickReplacement (some other.n)⟩]
  let second ← feedDice firstPaid [6]
  let .chooseDieReroll secondController _ firstNew [_] [] :: _ := second.pending | none
  let secondPaid ← runActions second [⟨.player payer, .pickReplacement (some own.n)⟩]
  let final ← feedDice secondPaid [4]
  return tp == payer && original == [2] && seen == original && firstNew == [6] &&
    firstController == opponent && secondController == payer &&
    (final.zone (.player payer .arms)).isEmpty && (final.zone (.player opponent .arms)).isEmpty &&
    (final.poolOf payer).actionPoints == 2 && final.zone .stack == []

#guard twoGlovesReroll == some true

private def replacedGlovesDestruction : Option Bool := do
  let (waiting, _, gloves) ← scabskinRoll 0 false (redirectDestroyed := true)
  let offered ← feedDice waiting [4]
  let (resolved, events) ← (step 64 offered ⟨.player opponent, .pickReplacement (some gloves.n)⟩).toOption
  return !events.contains (.destroyed gloves) &&
    (resolved.zone (.player opponent .deck)).length == 1 &&
    (resolved.zone (.player opponent .graveyard)).isEmpty &&
    (resolved.poolOf payer).actionPoints == 2 && resolved.zone .stack == []

#guard replacedGlovesDestruction == some true

end FabTest.EvrDiceSimulations

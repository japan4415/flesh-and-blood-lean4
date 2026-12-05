module

import FabCards.OUT
import Fab.Invariant.Info
import FabTest.CruSimulationFixtures
meta import FabCards.OUT
meta import Fab.Invariant.Info
meta import FabTest.CruSimulationFixtures

namespace FabTest.ArsenalAttackSupport

open Fab FabCards FabTest.CruSimulationFixtures

private def attack := WTR.WTR_203_R
private def premeditate := OUT.OUT_188_R
private def ponder := DYN.DYN_244
private def diseases := [OUT.OUT_235, OUT.OUT_236, OUT.OUT_234]

private def board (cards : List CardDef) (active : PlayerId := payer) : GameState :=
  let s : GameState := {
    config := .ccDuel, cards := ⟨[attack, premeditate, ponder] ++ diseases ++ cards⟩,
    turn := 6, active := some active, turnOrder := [payer, opponent], phase := .actionPhase,
    pending := [.priority active 0] }
  let assets : AssetPool := { resources := 12, actionPoints := 6 }
  (((s.setLife payer 30).setLife opponent 30).setPool payer assets).setPool opponent assets

private def act (kind : ActionKind) : Action := ⟨.player payer, kind⟩
private def other (kind : ActionKind) : Action := ⟨.player opponent, kind⟩

private def stored (s : GameState) (owner : PlayerId) (card : CardDef) (hidden := true) :
    Option (GameState × ObjId) :=
  (placeCard s owner .arsenal card).map fun (state, id) =>
    (updateSingleObject state id (fun object => { object with faceDown := hidden }), id)

private def count (s : GameState) (p : PlayerId) (c : CardDef) : Nat :=
  (s.zone (.player p .permanent)).countP fun id => (s.cardDefOf? id).any (·.id == c.id)

private def openAttack (s : GameState) (origin : ZoneKind) (card : CardDef := attack) :
    Option GameState := do
  let (s, id) ← if origin == .arsenal then stored s payer card else placeCard s payer origin card
  runActions s (act (.playCard id) :: passBoth ++ passBoth)

private def selfDefend (hidden : Bool) : Option Bool := do
  let card := OUT.OUT_184_R
  let (s, id) ← stored (board [card] opponent) payer card hidden
  let (without, excluded) ← stored (board [card] opponent) payer attack hidden
  let attackFirst (state : GameState) : Option GameState := do
    let (state, incoming) ← placeInHand state opponent attack
    runActions state (other (.playCard incoming) :: passBoth.reverse ++ passBoth.reverse)
  let defending ← attackFirst s
  let regular ← attackFirst without
  let finished ← runActions defending [act (.defendCard id), act .defendDone]
  let link ← finished.combat.bind CombatChain.activeLink?
  let [defended] := link.defending | none
  return !(legalActions regular).contains (act (.defendCard excluded)) &&
    (finished.cardDefOf? defended).any (·.id == card.id) &&
    !link.defendingFromHand.contains defended && (finished.obj? defended).any (!·.faceDown)

#guard [false, true].all fun hidden => selfDefend hidden == some true

private def scout (card : CardDef) (bonus : Nat) (target : PlayerId) : Option Bool := do
  let (s, support) ← placeInHand (board [card]) payer card
  let (s, top) ← placeCard s target .deck attack
  let viewed ← runActions s ([act (.playCard support), act (.pickHeroTarget target)] ++ passBoth)
  let prepared ← runActions viewed [act (.pickShuffleCard none)]
  let handAttack ← openAttack prepared .hand
  let handLink ← handAttack.combat.bind CombatChain.activeLink?
  let handFinished ← runActions handAttack (other .defendDone :: passBoth ++ passBoth ++ passBoth)
  let arsenalAttack ← openAttack handFinished .arsenal
  let arsenalLink ← arsenalAttack.combat.bind CombatChain.activeLink?
  let arsenalFinished ← runActions arsenalAttack (other .defendDone :: passBoth ++ passBoth ++ passBoth)
  let next ← openAttack arsenalFinished .arsenal
  let nextLink ← next.combat.bind CombatChain.activeLink?
  return (view payer viewed).selectionChoices == [(top, attack.id)] &&
    (view opponent viewed).selectionChoices.isEmpty && prepared.locate top == some (.player target .deck) &&
    linkAttackPower handAttack handLink == 4 &&
    linkAttackPower arsenalAttack arsenalLink == 4 + bonus &&
    linkAttackPower next nextLink == 4

#guard [(OUT.OUT_225_R, 3), (OUT.OUT_226_Y, 2), (OUT.OUT_227_B, 1)].all fun (card, bonus) =>
  card.front.wfBool && [payer, opponent].all (fun target => scout card bonus target == some true)

private def rewardAndBonus : Option Bool := do
  let (s, support) ← placeInHand (board []) payer premeditate
  let prepared ← runActions s (act (.playCard support) :: passBoth)
  let first ← openAttack prepared .hand
  let firstLink ← first.combat.bind CombatChain.activeLink?
  let hit ← runActions first (other .defendDone :: passBoth ++ passBoth)
  let rewarded ← resolveSingleTrigger hit
  let between ← runActions rewarded passBoth
  let second ← openAttack between .arsenal
  let secondLink ← second.combat.bind CombatChain.activeLink?
  let completed ← runActions second (other .defendDone :: passBoth ++ passBoth)
  return prepared.delayedTriggers.length == 1 && count rewarded payer ponder == 1 &&
    linkAttackPower first firstLink == 4 && linkAttackPower second secondLink == 7 &&
    count completed payer ponder == 1 && completed.pendingTriggers.isEmpty

#guard premeditate.front.wfBool && rewardAndBonus == some true

private def infect (card : CardDef) (mask : Nat) : Option Bool := do
  let own := diseases.zipIdx.filterMap fun (disease, i) => if mask.testBit i then some disease else none
  let s ← own.foldlM (fun state disease => (placeCard state payer .permanent disease).map Prod.fst) (board [card])
  let (s, _) ← placeCard s opponent .permanent OUT.OUT_235
  let (s, id) ← placeInHand s payer card
  let attacking ← runActions s (act (.playCard id) :: passBoth)
  let exposed ← resolveSingleTrigger attacking
  return diseases.all fun disease =>
    count exposed opponent disease ==
      (if own.contains disease then 1 else 0) + (if disease == OUT.OUT_235 then 1 else 0)

#guard [OUT.OUT_192_R, OUT.OUT_193_Y, OUT.OUT_194_B].all fun card =>
  card.front.wfBool && (List.range 8).all (fun mask => infect card mask == some true)

end FabTest.ArsenalAttackSupport

module

import FabCards.DYN
import Fab.Invariant.Info
import FabTest.CruSimulationFixtures
meta import FabCards.DYN
meta import Fab.Invariant.Info
meta import FabTest.CruSimulationFixtures

namespace FabTest.ContractDeckTop

open Fab FabCards FabTest.CruSimulationFixtures

private def contractCard := DYN.DYN_124_R
private def ordinary := WTR.WTR_203_R
private def seerstone := DYN.DYN_193
private def ponder := DYN.DYN_244

private def board (cards : List CardDef) : GameState :=
  let s : GameState := {
    config := .ccDuel
    cards := ⟨[contractCard, ordinary, seerstone, ponder] ++ cards⟩
    turn := 6, active := some payer, turnOrder := [payer, opponent], phase := .actionPhase
    pending := [.priority payer 0] }
  ((s.setLife payer 30).setLife opponent 30).setPool payer { resources := 12, actionPoints := 4 }

private def act (kind : ActionKind) : Action := ⟨.player payer, kind⟩
private def other (kind : ActionKind) : Action := ⟨.player opponent, kind⟩

private def putEither (s : GameState) (target : PlayerId) :
    Option (GameState × ObjId × ObjId) := do
  let (s, bottom) ← placeCard s target .deck ordinary
  let (s, top) ← placeCard s target .deck contractCard
  return (s, top, bottom)

private def bottomChoice (s : GameState) (top : ObjId) (bottom : Bool) : Option GameState :=
  runActions s ((if bottom then [act (.pickShuffleCard (some top))] else []) ++ [act (.pickShuffleCard none)])

private def isPrivatelyLooking (s : GameState) (top : ObjId) : Bool :=
  (view payer s).selectionChoices == [(top, contractCard.id)] &&
    (view opponent s).selectionChoices.isEmpty

private def arakni (hero : CardDef) (look bottom : Bool) : Option Bool := do
  let (s, heroId) ← placeCard (board [hero]) payer .hero hero
  let (s, ordinaryId) ← placeInHand s payer ordinary
  let noContract ← runActions s [act (.playCard ordinaryId)]
  let (s, top, bottomId) ← putEither s opponent
  let (s, id) ← placeInHand s payer contractCard
  let played ← runActions s [act (.playCard id)]
  let [trigger] := played.pendingTriggers | none
  let choosing ← runActions played [act (.pickTriggerStart payer)]
  let invalid := (legalActions choosing).contains (act (.pickTrigger trigger.id (some payer)))
  let options ← runActions choosing (act (.pickTrigger trigger.id (some opponent)) :: passBoth)
  let inspected ← runActions options [act (.pickMode (if look then 1 else 0))]
  let done ← if look then bottomChoice inspected top bottom else runActions inspected [act (.pickMay bottom)]
  return noContract.pendingTriggers.isEmpty && trigger.source == heroId && !invalid &&
    (isPrivatelyLooking inspected top == look) &&
    done.zone (.player opponent .deck) == (if bottom then [bottomId, top] else [top, bottomId]) &&
    (done.zone .stack).length == 1

#guard [DYN.DYN_113, DYN.DYN_114].all fun hero => hero.front.wfBool &&
  [false, true].all fun look => [false, true].all fun bottom => arakni hero look bottom == some true

private def cut (card : CardDef) (bonus : Nat) (hasContract bottom : Bool) : Option Bool := do
  let (s, top, bottomId) ← putEither (board [card]) opponent
  let (s, reaction) ← placeInHand s payer card
  let (s, id) ← placeInHand s payer (if hasContract then contractCard else ordinary)
  let attacking ← runActions s (act (.playCard id) :: passBoth ++ passBoth)
  let before ← runActions attacking (other .defendDone :: passBoth)
  let link ← before.combat.bind CombatChain.activeLink?
  let target ← link.attack
  let play := act (.playCard reaction)
  if !hasContract then return !(legalActions before).contains play
  let seen ← runActions before ([play, act (.pickObjectTarget target)] ++ passBoth)
  let done ← bottomChoice seen top bottom
  let enhanced ← done.combat.bind CombatChain.activeLink?
  return isPrivatelyLooking seen top && linkAttackPower done enhanced == linkAttackPower before link + bonus &&
    done.zone (.player opponent .deck) == (if bottom then [bottomId, top] else [top, bottomId])

#guard [(DYN.DYN_148_R, 3), (DYN.DYN_149_Y, 2), (DYN.DYN_150_B, 1)].all fun (card, bonus) =>
  card.front.wfBool && [false, true].all fun bottom =>
    cut card bonus true bottom == some true && cut card bonus false bottom == some true

private def see (empty bottom : Bool) : Option Bool := do
  let (s, weapon) ← placeCard (board []) payer .weapon seerstone
  let (s, top, lower) ← if empty then some (s, ⟨0⟩, ⟨0⟩) else putEither s payer
  let activation := act (.activateAbility weapon 0)
  let inspected ← runActions s (activation :: passBoth)
  let done ← if empty then some inspected else bottomChoice inspected top bottom
  let tokenCount := (done.zone (.player payer .permanent)).countP fun id =>
    (done.cardDefOf? id).any (·.id == ponder.id)
  return tokenCount == 1 && (done.poolOf payer).resources == 9 && (done.poolOf payer).actionPoints == 3 &&
    (legalActions done).contains activation &&
    (if empty then (done.zone (.player payer .deck)).isEmpty else
      isPrivatelyLooking inspected top &&
      done.zone (.player payer .deck) == (if bottom then [lower, top] else [top, lower]))

#guard seerstone.front.wfBool && [false, true].all fun empty =>
  [false, true].all fun bottom => see empty bottom == some true

end FabTest.ContractDeckTop

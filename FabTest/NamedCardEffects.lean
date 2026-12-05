module

import FabCards.DTD
import FabCards.DYN
import FabCards.HNT
import FabCards.OUT
import FabCards.PEN
import FabTest.CruSimulationFixtures
meta import FabCards.DTD
meta import FabCards.DYN
meta import FabCards.HNT
meta import FabCards.OUT
meta import FabCards.PEN
meta import FabTest.CruSimulationFixtures

namespace FabTest.NamedCardEffects

open Fab FabCards FabTest.CruSimulationFixtures

private def named : CardDef :=
  { id := ⟨"fixture-named-attack"⟩
    front := {
      name := "Fixture named attack", types := [.action], subtypes := [.attack]
      power := some 6, defense := some 3, color := some .blue, pitch := some 3
      supertypes := [.class_ .brute], cost := some { actionPoints := 1 } } }

private def censor := DTD.DTD_226_R
private def nullZone := HNT.HNT_251_B
private def speechless := PEN.PEN_301_B
private def head := OUT.OUT_052_R
private def symbiosis := DYN.DYN_215_Y

private def board : GameState :=
  let s : GameState := {
    config := .ccDuel, cards := ⟨[named, censor, nullZone, speechless, head, symbiosis]⟩,
    active := some payer, turn := 4, phase := .actionPhase, turnOrder := [payer, opponent],
    pending := [.priority payer 0] }
  ((s.setLife payer 30).setLife opponent 30).setPool payer { actionPoints := 4, resources := 5 }

private def act (kind : ActionKind) : Action := ⟨.player payer, kind⟩
private def other (kind : ActionKind) : Action := ⟨.player opponent, kind⟩

private def chooseName (s : GameState) (name : String := named.front.name) : Option GameState := do
  let .chooseModal player _ _ _ modes _ :: _ := s.pending | none
  let selection ← modes.findIdx? fun
    | .prim (.restrictNamedCard (some value) _) | .prim (.modifyCardsByName _ (some value)) => name == value
    | _ => false
  runActions s [⟨.player player, .pickMode selection⟩]

private def restrictsHitHero : Option Bool := do
  let (s, first) ← placeInHand board payer named
  let (s, second) ← placeInHand s opponent named
  let (s, held) ← placeInHand s payer censor
  let defending ← runActions s (act (.playCard held) :: passBoth ++ passBoth)
  let damaged ← runActions defending (other .defendDone :: passBoth ++ passBoth)
  let choosing ← resolveSingleTrigger damaged
  let resolved ← chooseName choosing
  let currentEnds := resolved.finishTurnEffects
  let next := ({ currentEnds with active := some opponent, turn := currentEnds.turn + 1 }).startTurnEffects
  let blocked (game : GameState) (id : ObjId) (player : PlayerId) :=
    game.isCardNameRestricted id (forPlay := true) (fromHand := true) (announcing := some player)
  return censor.front.wfBool && resolved.lifeOf opponent == 25 && !blocked resolved first payer &&
    blocked resolved second opponent && canPitchCard resolved opponent second &&
    blocked currentEnds second opponent && blocked next second opponent &&
    !blocked next.finishTurnEffects second opponent

#guard restrictsHitHero == some true

private def namedItem (card : CardDef) (crank : Bool) : Option (GameState × ObjId × ObjId × ObjId) := do
  let (s, handCard) ← placeInHand board payer named
  let (s, arsenalCard) ← placeCard s payer .arsenal named
  let (s, held) ← placeInHand s payer card
  let cast ← runActions s (act (.playCard held) :: passBoth)
  let entered ← if card.id == nullZone.id then runActions cast [act (.pickMay crank)] else some cast
  let choosing ← resolveSingleTrigger entered
  let resolved ← chooseName choosing
  let [source] := resolved.zone (.player payer .permanent) | none
  return (resolved, handCard, arsenalCard, source)

private def restrictsOnlyHand (card : CardDef) (crank : Bool) : Option Bool := do
  let (s, handCard, arsenalCard, source) ← namedItem card crank
  let (s, deckCard) ← placeCard s payer .deck named
  let isNull := card.id == nullZone.id
  let steam := ((s.obj? source).map (·.counterCount .steam)).getD 0
  let leave := if isNull then .startPhaseWork payer else .actionPhaseStart payer
  let setup :=
    if isNull then
      updateSingleObject s source (·.removeCounterVal .steam steam)
    else s
  let phaseFrames := if isNull then [leave, .actionPhaseStart payer] else [leave]
  let (expiring, _) ← (advance 64 { setup with pending := phaseFrames ++ [.priority payer 0] } []).toOption
  let expired ← resolveSingleTrigger expiring
  return card.front.wfBool && !canPlayCard s payer handCard && canPlayCard s payer arsenalCard &&
    canPitchCard s payer handCard == !isNull && canPitchCard s payer deckCard .deck == !isNull && steam == (if isNull then if crank then 1 else 2 else 0) &&
    expired.locate source == none && canPlayCard expired payer handCard && canPitchCard expired payer handCard

#guard restrictsOnlyHand nullZone true == some true && restrictsOnlyHand nullZone false == some true
#guard restrictsOnlyHand speechless false == some true

private def higherLifeAllowsInstant : Option Bool := do
  let s := { board with active := some opponent, pending := [.priority payer 0] }
  let (s, held) ← placeInHand s payer speechless
  return !canPlayCard s payer held true && canPlayCard (s.setLife payer 31) payer held true &&
    !canPlayCard (s.setLife payer 29) payer held true

#guard higherLifeAllowsInstant == some true

private def modifiesNamesake (card : CardDef) (grantsClass : Bool) : Option Bool := do
  let (s, defendingCard) ← placeInHand board opponent named
  let (s, held) ← placeInHand s payer card
  let triggered ← runActions s (act (.playCard held) :: passBoth)
  let choosing ← resolveSingleTrigger triggered
  let selected ← chooseName choosing
  let carriesOwnChoice := (chooseName choosing card.front.name).isSome
  let improved (state : GameState) (id : ObjId) := (state.characteristics id).any fun chars =>
    chars.supertypes.contains (.class_ .brute) &&
      chars.supertypes.contains (.class_ .illusionist) == grantsClass &&
      chars.power == some (if grantsClass then 6 else 7)
  let defended ← runActions selected (passBoth ++ [other (.defendCard defendingCard), other .defendDone])
  let link ← defended.combat.bind CombatChain.activeLink?
  let id ← link.defending.head?
  let removed := if grantsClass then defended.finishTurnEffects else defended.expireEffects .thisCombatChain
  return card.front.wfBool && carriesOwnChoice == grantsClass && improved defended id &&
    defended.pendingTriggers.isEmpty && (removed.characteristics id).any (fun chars =>
      !chars.supertypes.contains (.class_ .illusionist) && chars.power == some 6)

#guard modifiesNamesake head false == some true && modifiesNamesake symbiosis true == some true

end FabTest.NamedCardEffects

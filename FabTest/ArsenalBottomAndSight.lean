module

import FabCards.HVY
import FabCards.MPG
import FabTest.CruSimulationFixtures
meta import FabCards.HVY
meta import FabCards.MPG
meta import FabTest.CruSimulationFixtures

namespace FabTest.ArsenalBottomAndSight

open Fab FabCards FabTest.CruSimulationFixtures

private def filler (name : String) : CardDef :=
  { id := ⟨name⟩, front := { name, types := [.action], cost := some { actionPoints := 1 } } }

private def handCard := filler "Private arsenal simulation hand"
private def topCard := filler "Private arsenal simulation deck top"
private def ownTop := filler "Arsenal simulation own top"

private def board (card : CardDef) : GameState :=
  let s : GameState := {
    config := .ccDuel, cards := ⟨[card, handCard, topCard, ownTop, DYN.DYN_244]⟩,
    active := some payer, turn := 3, turnOrder := [payer, opponent],
    phase := .actionPhase, pending := [.priority payer 0] }
  ((s.setLife payer 25).setLife opponent 25).setPool payer { actionPoints := 2, resources := 6 }

private def act (kind : ActionKind) : Action := ⟨.player payer, kind⟩

private def views (state : GameState) (ids : List ObjId) : Bool :=
  match state.pending.head? with
  | some (.chooseShuffleCards owner 0 _ _ _ choice) =>
    owner == payer && (choice.bind (·.viewedCards)) == some ids
  | _ => false

private def secrets (fromArsenal : Bool) : Option Bool := do
  let card := HVY.HVY_212_Y
  let (s, spell) ← placeCard (board card) payer (if fromArsenal then .arsenal else .hand) card
  let (s, privateHand) ← placeInHand s opponent handCard
  let (s, privateTop) ← placeCard s opponent .deck topCard
  let (s, drawId) ← placeCard s payer .deck ownTop
  let handView ← runActions s ([act (.playCard spell), act (.pickHeroTarget opponent)] ++ passBoth)
  let deckView ← runActions handView [act (.pickShuffleCard none)]
  let settled ← runActions deckView [act (.pickShuffleCard none)]
  return card.wfBool && views handView [privateHand] && views deckView [privateTop] &&
    settled.locate privateHand == some (.player opponent .hand) &&
    settled.locate privateTop == some (.player opponent .deck) &&
    (settled.locate drawId).isNone == fromArsenal &&
    (settled.zone (.player payer .hand)).length == (if fromArsenal then 1 else 0)

#guard [false, true].all fun fromArsenal => secrets fromArsenal == some true

private def bottom (player : PlayerId) (card : ObjId) : List Action :=
  [⟨.player player, .pickShuffleCard (some card)⟩, ⟨.player player, .pickShuffleCard none⟩]

private def hasOnBottom (s : GameState) (p : PlayerId) (card : CardDef) : Bool :=
  ((s.zone (.player p .deck)).getLast?.bind s.cardDefOf?).any (·.id == card.id)

private def dissolve (ownHasArsenal : Bool) : Option Bool := do
  let card := HVY.HVY_253_Y
  let (s, spell) ← placeInHand (board card) payer card
  let (s, opponentCard) ← placeCard s opponent .arsenal topCard
  let (s, _) ← placeCard s opponent .deck handCard
  let (s, own) ← if ownHasArsenal then placeCard s payer .arsenal handCard else some (s, spell)
  let choosing ← runActions s (act (.playCard spell) :: passBoth)
  let after ← runActions choosing ((if ownHasArsenal then bottom payer own else []) ++ bottom opponent opponentCard)
  return card.wfBool && hasOnBottom after opponent topCard &&
    hasOnBottom after payer handCard == ownHasArsenal &&
    [payer, opponent].all (fun player => (after.zone (.player player .arsenal)).isEmpty &&
      controlledPermanentCount after player DYN.DYN_244.id == 1)

#guard [false, true].all fun own => dissolve own == some true

private def fault (ownHasArsenal : Bool) : Option Bool := do
  let card := MPG.MPG_032_R
  let (s, spell) ← placeInHand (board card) payer card
  let (s, opponentCard) ← placeCard s opponent .arsenal topCard
  let (s, own) ← if ownHasArsenal then placeCard s payer .arsenal handCard else some (s, spell)
  let attack ← runActions s (act (.playCard spell) :: passBoth)
  let first ← attack.combat.bind CombatChain.activeLink?
  let damage ← runActions attack (passBoth ++ [⟨.player opponent, .defendDone⟩] ++ passBoth ++ passBoth)
  let choosing ← resolveSingleTrigger damage
  let after ← runActions choosing ((if ownHasArsenal then bottom payer own else []) ++ bottom opponent opponentCard)
  let resolved ← after.combat.bind CombatChain.activeLink?
  return card.wfBool && linkAttackPower attack first == (if ownHasArsenal then 8 else 7) &&
    linkAttackPower after resolved == 7 && hasOnBottom after opponent topCard &&
    hasOnBottom after payer handCard == ownHasArsenal

#guard [false, true].all fun own => fault own == some true

end FabTest.ArsenalBottomAndSight

module

import FabCards.PEN
import FabTest.CruSimulationFixtures
meta import FabCards.PEN
meta import FabTest.CruSimulationFixtures

namespace FabTest.PenPhoenixAndCreation

open Fab FabCards FabTest.CruSimulationFixtures

private def strike : CardDef :=
  { id := ⟨"Fixture attack"⟩
    front := {
      name := "Fixture attack", types := [.action], subtypes := [.attack], power := some 4,
      cost := some { actionPoints := 1 } } }

private def chi : CardDef :=
  { id := ⟨"Fixture chi"⟩
    front := { name := "Inner Chi", types := [.resource], subtypes := [.chi], pitch := some 3, pitchAsset := .chi } }

private def act (kind : ActionKind) : Action := ⟨.player payer, kind⟩
private def other (kind : ActionKind) : Action := ⟨.player opponent, kind⟩

private def board (cards : List CardDef) : GameState :=
  let s : GameState := {
    config := .ccDuel, cards := ⟨cards ++ [strike, UPR.UPR_101_R, chi, DYN.DYN_065, DYN.DYN_244]⟩,
    active := some payer, turn := 6, phase := .actionPhase, turnOrder := [payer, opponent],
    pending := [.priority payer 0] }
  ((s.setLife payer 20).setLife opponent 40).setPool payer { resources := 8, actionPoints := 4 }

private def play (s : GameState) (player : PlayerId) (card : CardDef) : Option GameState := do
  let (s, id) ← placeInHand s player card
  let priority := if player == payer then [] else [act .pass]
  let passes := if player == payer then passBoth else passBoth.reverse
  runActions s (priority ++ [⟨.player player, .playCard id⟩] ++ passes)

private def fire (accept : Bool) : Option Bool := do
  let card := PEN.PEN_255_R
  let (s, flame) ← placeInHand (board [card]) payer UPR.UPR_101_R
  let (s, extra) ← placeInHand s payer strike
  let (s, _) ← placeCard s payer .deck strike
  let attacking ← play s payer card
  let offered ← resolveSingleTrigger attacking
  let chosen ← runActions offered [act (.pickMay accept)]
  let done ← if accept then runActions chosen [act (.pickDiscardCard flame)] else some chosen
  let link ← done.combat.bind CombatChain.activeLink?
  return card.front.wfBool && linkAttackPower done link == (if accept then 4 else 2) &&
    (done.zone (.player payer .hand)).contains extra &&
    (done.zone (.player payer .deck)).isEmpty == accept &&
    (done.zone (.player payer .graveyard)).length == (if accept then 1 else 0)

#guard [true, false].all fun accept => fire accept == some true

private def crown : Option Bool := do
  let card := PEN.PEN_256_R
  let bannerman := PEN.PEN_257_R
  let (s, _) ← placeCard (board [card, bannerman]) payer .graveyard bannerman
  let (s, hidden) ← placeCard s payer .graveyard bannerman
  let s := updateSingleObject s hidden Object.conceal
  let (s, _) ← placeCard s opponent .graveyard bannerman
  let (s, _) ← placeCard s payer .graveyard strike
  let attacking ← play s payer card
  let done ← resolveSingleTrigger attacking
  let link ← done.combat.bind CombatChain.activeLink?
  return card.front.wfBool && linkAttackPower done link == 3

#guard crown == some true

private def bannerman (card token : CardDef) (take : Bool) : Option Bool := do
  let (s, flame) ← placeCard (board [card, token]) payer .deck UPR.UPR_101_R
  let (s, wrong) ← placeCard s payer .deck strike
  let searching ← play s payer card
  let choices := legalActions searching
  let selected := if take then [act (.pickShuffleCard (some flame))] else []
  let shuffled ← runActions searching (selected ++ [act (.pickShuffleCard none)])
  let done ← runActions shuffled [⟨.chance, .shuffleOrder ((shuffled.zone (.player payer .deck)).reverse)⟩]
  return card.front.wfBool && choices.contains (act (.pickShuffleCard (some flame))) &&
    !choices.contains (act (.pickShuffleCard (some wrong))) &&
    (done.zone (.player payer .hand)).length == (if take then 1 else 0) &&
    (done.zone (.player payer .permanent)).any (fun id => (done.cardDefOf? id).any (·.id == token.id))

#guard [(PEN.PEN_257_R, DYN.DYN_244), (PEN.PEN_258_R, TCC.TCC_107),
  (PEN.PEN_259_R, TCC.TCC_105), (PEN.PEN_260_R, HVY.HVY_240)].all fun (card, token) =>
    [true, false].all fun take => bannerman card token take == some true

private def creationAttack (card : CardDef) (creator : PlayerId) (token : Bool) : Option Bool := do
  let id := if token then DYN.DYN_244.id else DYN.DYN_065.id
  let s := { board [card] with objectsCreatedThisTurn := [(creator, id)] }
  let attacking ← play s payer card
  let link ← attacking.combat.bind CombatChain.activeLink?
  let positive := creator == payer && !token
  let power := (card.front.power.getD 0).toNat
  return card.front.wfBool && linkAttackPower attacking link ==
    (if card.id == PEN.PEN_270_B.id && positive then power + 1 else power) &&
    linkHasKeyword attacking link .goAgain == (card.id == PEN.PEN_269_B.id && positive)

#guard [PEN.PEN_269_B, PEN.PEN_270_B].all fun card =>
  [payer, opponent].all fun who => [true, false].all fun token => creationAttack card who token == some true

private def protector (token : Bool) : Option Bool := do
  let card := PEN.PEN_271_B
  let id := if token then DYN.DYN_244.id else DYN.DYN_065.id
  let s := { board [card] with objectsCreatedThisTurn := [(opponent, id)] }
  let (s, reaction) ← placeInHand s opponent card
  let attacking ← play s payer strike
  let reacting ← runActions attacking (passBoth ++ [other .defendDone] ++ passBoth)
  let defended ← runActions reacting ([act .pass, other (.playCard reaction)] ++ passBoth.reverse)
  let link ← defended.combat.bind CombatChain.activeLink?
  return card.front.wfBool && linkTotalDefense defended link == (if token then 2 else 3)

#guard [true, false].all fun token => protector token == some true

private def lookWithin (take : Bool) : Option Bool := do
  let card := PEN.PEN_273_B
  let (s, omen) ← placeCard (board [card]) payer .deck chi
  let (s, wrong) ← placeCard s payer .deck strike
  let searching ← play s payer card
  let selected := if take then [act (.pickShuffleCard (some omen))] else []
  let (shuffling, events) ← selected.foldlM (fun (state, earlier) action => do
    let (next, later) ← (step 64 state action).toOption
    return (next, earlier ++ later)) (searching, [])
  let (shuffled, confirmed) ← (step 64 shuffling (act (.pickShuffleCard none))).toOption
  let done ← runActions shuffled [⟨.chance, .shuffleOrder [wrong, omen]⟩]
  return card.front.wfBool && (done.zone (.player payer .deck)).head? == some (if take then omen else wrong) &&
    ((events ++ confirmed).any fun event => event == .revealed payer omen chi.id) == take

#guard [true, false].all fun take => lookWithin take == some true

end FabTest.PenPhoenixAndCreation

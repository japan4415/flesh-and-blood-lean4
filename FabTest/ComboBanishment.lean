module

import FabCards.HNT
import FabCards.HVY
import FabCards.MST
import FabCards.OUT
import FabCards.PEN
import FabCards.UPR
import FabTest.CruSimulationFixtures
meta import FabCards.HNT
meta import FabCards.HVY
meta import FabCards.MST
meta import FabCards.OUT
meta import FabCards.PEN
meta import FabCards.UPR
meta import FabTest.CruSimulationFixtures

namespace FabTest.ComboBanishment

open Fab FabCards FabTest.CruSimulationFixtures

private def attack (name : String) (tags : List Supertype := []) (keywords : List KeywordInst := [.goAgain])
    (color : ColorStrip := .red) : CardDef :=
  { id := ⟨name⟩
    front := {
      name, supertypes := tags, types := [.action], subtypes := [.attack], color, power := some 3,
      defense := some 3, cost := some { actionPoints := 1 }, keywords } }

private def regular := attack "Fixture ordinary attack"
private def draconic := attack "Fixture Draconic attack" [.talent .draconic]
private def combo := attack "Fixture Combo attack" [] [.combo, .goAgain]

private def board (cards : List CardDef) : GameState :=
  let s : GameState :=
    { config := .ccDuel, cards := ⟨cards ++ [regular, draconic, combo, DYN.DYN_065]⟩, turn := 6,
      active := some payer, phase := .actionPhase, turnOrder := [payer, opponent], pending := [.priority payer 0] }
  let ready := ((s.setLife payer 40).setLife opponent 40).setPool payer { actionPoints := 8, resources := 10, chi := 3 }
  ready.setPool opponent { actionPoints := 8, resources := 10 }

private def ours (kind : ActionKind) : Action := ⟨.player payer, kind⟩
private def theirs (kind : ActionKind) : Action := ⟨.player opponent, kind⟩

private def play (s : GameState) (card : CardDef) : Option GameState := do
  let (s, id) ← placeInHand s payer card
  runActions s (ours (.playCard id) :: passBoth)

private def hit (s : GameState) : Option GameState :=
  runActions s (passBoth ++ [theirs .defendDone] ++ passBoth ++ passBoth)

private def previous (s : GameState) (card : CardDef) : Option GameState := do
  let attacking ← play s card
  let dealt ← hit attacking
  runActions dealt passBoth

private def permission (s : GameState) (player : PlayerId) (card : CardDef) : Bool :=
  (s.zone (.player player .banished)).any fun id =>
    (s.cardDefOf? id).any (·.id == card.id) && canPlayFromBanished s player id

private def tempo (hits : Nat) : Option Bool := do
  let card := UPR.UPR_161_R
  let (s, _) ← placeCard (board [card]) payer .deck combo
  let ready ← (List.replicate hits regular).foldlM previous s
  let attacking ← play ready card
  let dealt ← hit attacking
  let finished ← if hits >= 2 then resolveSingleTrigger dealt else some dealt
  return card.front.wfBool && permission finished payer combo == (hits >= 2)

#guard [1, 2].all fun prior => tempo prior == some true

private def devotion (matchesDraconic : Bool) : Option Bool := do
  let card := HNT.HNT_072_R
  let ready ← previous (board [card]) (if matchesDraconic then draconic else regular)
  let attacking ← play ready card
  let dealt ← hit attacking
  let finished ← if matchesDraconic then resolveSingleTrigger dealt else some dealt
  return card.front.wfBool && permission finished payer card == matchesDraconic

#guard [false, true].all fun qualifies => devotion qualifies == some true

private def harmony (matchesCombo : Bool) : Option Bool := do
  let card := HVY.HVY_247_B
  let top := if matchesCombo then combo else regular
  let (s, _) ← placeCard (board [card]) payer .deck top
  let ready ← play s card
  let [eligible] := ready.zone (.player payer .banished) | none
  let attacking ← if matchesCombo then runActions ready (ours (.playCard eligible) :: passBoth)
    else play ready combo
  let link ← attacking.combat.bind CombatChain.activeLink?
  return card.front.wfBool && permission ready payer top == matchesCombo && linkAttackPower attacking link == 4

#guard [false, true].all fun qualifies => harmony qualifies == some true

private def searchPick (s : GameState) (id : ObjId) : Option GameState := do
  let shuffled ← runActions s [ours (.pickShuffleCard (some id)), ours (.pickShuffleCard none)]
  let deck := Zone.player payer .deck
  runActions shuffled [⟨.chance, .shuffleOrder (shuffled.zone deck)⟩]

private def wander (pay : Bool) : Option Bool := do
  let card := OUT.OUT_053_Y
  let (s, searched) ← placeCard (board [card]) payer .deck combo
  let (s, discard) ← placeInHand s payer regular
  let attacking ← play s card
  let dealt ← hit attacking
  let offered ← resolveSingleTrigger dealt
  let decision ← runActions offered [ours (.pickMay pay)]
  let finished ← if pay then searchPick decision searched else some decision
  return card.front.wfBool && permission finished payer combo == pay &&
    (finished.locate discard).isNone == pay

#guard [false, true].all fun pay => wander pay == some true

private def zen (hero : CardDef) : Option Bool := do
  let (s, id) ← placeCard (board [hero]) payer .hero hero
  let (s, searched) ← placeCard s payer .deck combo
  let ready ← runActions s (ours (.activateAbility id 0) :: passBoth)
  let finished ← searchPick ready searched
  return hero.front.wfBool && (finished.poolOf payer).chi == 0 && permission finished payer combo &&
    !(legalActions finished).contains (ours (.activateAbility id 0)) &&
    (finished.zone (.player payer .hand)).any (fun card => (finished.cardDefOf? card).any (·.id == DYN.DYN_065.id))

#guard [MST.MST_046, MST.MST_047].all fun card => zen card == some true

private def bubble (hasRed : Bool) : Option Bool := do
  let card := HNT.HNT_154_R
  let blue := attack "Fixture blue preview" [] [] .blue
  let (s, redId) ← placeCard (board [card, blue]) payer .deck (if hasRed then regular else blue)
  let (s, blueId) ← placeCard s payer .deck blue
  let (s, spell) ← placeInHand s payer card
  let paid ← runActions s [ours (.playCard spell), ours .pass]
  let (revealed, events) ← (step 64 paid (theirs .pass)).toOption
  let deck := Zone.player payer .deck
  let finished ← runActions revealed [⟨.chance, .shuffleOrder (revealed.zone deck)⟩]
  return card.front.wfBool && events.contains (.revealed payer blueId blue.id) &&
    events.contains (.revealed payer redId (if hasRed then regular.id else blue.id)) &&
    permission finished payer regular == hasRed && (finished.zone deck).length == (if hasRed then 1 else 2)

#guard [false, true].all fun red => bubble red == some true

private def shimmering : Option Bool := do
  let card := PEN.PEN_129_B
  let (s, reaction) ← placeInHand (board [card]) opponent card
  let attacking ← play s regular
  let reacting ← runActions attacking (passBoth ++ [theirs .defendDone] ++ passBoth ++ [ours .pass])
  let blocked ← runActions reacting (theirs (.playCard reaction) :: passBoth.reverse)
  let dealt ← runActions blocked passBoth
  let resolving ← runActions dealt passBoth
  let bounced ← resolveSingleTrigger resolving
  let (closed, _) ← (advance 64 { bounced with pending := [.combatStep .close ⟨0⟩] } []).toOption
  return card.front.wfBool && permission bounced opponent card && !permission closed opponent card

#guard shimmering == some true

end FabTest.ComboBanishment

module

import FabCards.SEA
import FabCards.HVY
import FabCards.HNT
import FabCards.DTD
import FabTest.CruSimulationFixtures
meta import FabCards.SEA
meta import FabCards.HVY
meta import FabCards.HNT
meta import FabCards.DTD
meta import FabTest.CruSimulationFixtures

namespace FabTest.PreparedAttackModifiers

open Fab FabCards FabTest.CruSimulationFixtures

private def attack (name : String) (power : Int) (color : Option ColorStrip := none)
    (arrow : Bool := false) : CardDef :=
  { id := ⟨name⟩
    front := {
      name, types := [.action], subtypes := if arrow then [.attack, .arrow] else [.attack]
      cost := some { actionPoints := 1 }, power := some power, color } }

private def costly := attack "Fixture high-power attack" 5 (some .blue)
private def ordinary := attack "Fixture low-power attack" 3

private def fixture (cards : List CardDef) : GameState :=
  let state : GameState := {
    config := .ccDuel, cards := ⟨[costly, ordinary, DYN.DYN_243, TCC.TCC_105, TCC.TCC_107] ++ cards⟩
    active := some payer, turn := 7, phase := .actionPhase, turnOrder := [payer, opponent]
    pending := [.priority payer 0] }
  ((state.setLife payer 40).setLife opponent 40).setPool payer { actionPoints := 8, resources := 15 }

private def act (kind : ActionKind) : Action := ⟨.player payer, kind⟩
private def other (kind : ActionKind) : Action := ⟨.player opponent, kind⟩

private def cast (s : GameState) (card : CardDef) (zone : ZoneKind := .hand) (pass : List Action := passBoth) :
    Option GameState := do
  let (s, id) ← placeCard s payer zone card
  runActions s (act (.playCard id) :: pass)

private def linkOf (s : GameState) : Option ChainLink := s.combat.bind CombatChain.activeLink?

private def closeAttack (s : GameState) : Option GameState :=
  runActions s ([other .defendDone] ++ passBoth ++ passBoth ++ passBoth ++ passBoth)

private def flying (card : CardDef) (matching : ColorStrip) (first : Option ColorStrip) : Option Bool := do
  let firstCard := attack "Fixture first attack" 3 first
  let later := attack "Fixture matching later attack" 3 matching
  let setup ← cast (fixture [card, firstCard, later]) card
  let firstAttack ← cast setup firstCard .hand (passBoth ++ passBoth)
  let firstLink ← linkOf firstAttack
  let ended ← closeAttack firstAttack
  let secondAttack ← cast ended later .hand (passBoth ++ passBoth)
  let secondLink ← linkOf secondAttack
  return linkHasKeyword firstAttack firstLink .goAgain &&
    linkAttackPower firstAttack firstLink == (if first == some matching then 4 else 3) &&
    !linkHasKeyword secondAttack secondLink .goAgain && linkAttackPower secondAttack secondLink == 3

#guard [(SEA.SEA_206_R, ColorStrip.red), (SEA.SEA_207_Y, .yellow), (SEA.SEA_208_B, .blue)].all
  fun (card, color) => [none, some .red, some .yellow, some .blue].all fun first =>
    flying card color first == some true

private def trot : Option Bool := do
  let card := HNT.HNT_240_B
  let setup ← cast (fixture [card]) card
  let strong ← cast setup costly .hand (passBoth ++ passBoth)
  let strongLink ← linkOf strong
  let ended ← closeAttack strong
  let weak ← cast ended ordinary .hand (passBoth ++ passBoth)
  let weakLink ← linkOf weak
  let next ← closeAttack weak
  let secondWeak ← cast next ordinary .hand (passBoth ++ passBoth)
  let secondWeakLink ← linkOf secondWeak
  return !linkHasKeyword strong strongLink .goAgain && linkHasKeyword weak weakLink .goAgain &&
    !linkHasKeyword secondWeak secondWeakLink .goAgain

#guard trot == some true

private def hammerhead (firstHarpoon : Bool) : Option Bool := do
  let bow := SEA.SEA_084
  let plain := attack "Fixture plain arrow" 4 none true
  let harpoon := attack "Fixture Harpoon" 4 none true
  let (s, source) ← placeCard (fixture [bow, plain, harpoon]) payer .weapon bow
  let activation := act (.activateAbility source 0)
  let prepared ← runActions s (activation :: passBoth)
  let nonArrow ← cast prepared ordinary .hand (passBoth ++ passBoth)
  let nonArrowLink ← linkOf nonArrow
  let closed ← closeAttack nonArrow
  let first ← cast closed (if firstHarpoon then harpoon else plain) .arsenal (passBoth ++ passBoth)
  let firstLink ← linkOf first
  let ended ← closeAttack first
  let later ← cast ended harpoon .arsenal (passBoth ++ passBoth)
  let laterLink ← linkOf later
  return (prepared.obj? source).any (·.tapped) &&
    (prepared.poolOf payer).resources == 11 && (prepared.poolOf payer).actionPoints == 8 &&
    !(legalActions prepared).contains activation && linkAttackPower nonArrow nonArrowLink == 3 &&
    linkAttackPower first firstLink == 8 && linkHasKeyword first firstLink .overpower == firstHarpoon &&
    linkAttackPower later laterLink == 4 && !linkHasKeyword later laterLink .overpower

#guard [false, true].all fun yes => hammerhead yes == some true

private def dabble (pitch : Option Nat) (empty : Bool) : Option Bool := do
  let card := DTD.DTD_169_R
  let top := { ordinary with
    id := ⟨"fixture-dabble-deck-top"⟩
    front := { ordinary.front with pitch } }
  let original := fixture [card, top]
  let (s, deckTop) ← if empty then some (original, none) else
    (placeCard original payer .deck top).map (fun (board, id) => (board, some id))
  let pending ← cast s card
  let attacked ← resolveSingleTrigger pending
  let link ← linkOf attacked
  return linkAttackPower attacked link == 5 - (if empty then 0 else pitch.getD 0) &&
    deckTop.all (fun id => (attacked.locate id).isNone) &&
    (attacked.zone (.player payer .banished)).length == (if empty then 0 else 1)

#guard [none, some 1, some 2, some 3].all fun pitch =>
  [false, true].all fun empty => dabble pitch empty == some true

private def chapeau : Option Bool := do
  let card := HVY.HVY_055
  let (s, source) ← placeCard (fixture [card]) payer .head card
  let activation := act (.activateAbility source 0)
  let (funded, token) ← placeCard s payer .permanent DYN.DYN_243
  let choosing ← runActions funded [activation]
  let paid ← runActions choosing (act (.pickObjectTarget token) :: passBoth)
  let attacking ← cast paid ordinary
  let started ← resolveSingleTrigger attacking
  let link ← linkOf started
  let settled ← runActions started (passBoth ++ [other .defendDone] ++ passBoth ++ passBoth)
  let rewarded ← resolveSingleTrigger settled
  let tokens := ((rewarded.zone (.player payer .permanent)).filterMap rewarded.cardDefOf?).map (·.id)
  return !(legalActions s).contains activation && (paid.locate token).isNone &&
    (paid.poolOf payer).actionPoints == (s.poolOf payer).actionPoints &&
    link.pendingWagers.length == 1 &&
    tokens.contains TCC.TCC_105.id && tokens.contains TCC.TCC_107.id

#guard chapeau == some true

end FabTest.PreparedAttackModifiers

module

import FabCards.SEA
import Fab.Rules.Setup
import FabTest.CruSimulationFixtures
meta import FabCards.SEA
meta import Fab.Rules.Setup
meta import FabTest.CruSimulationFixtures

namespace FabTest.TreasureIsland

open Fab FabCards FabTest.CruSimulationFixtures

private def treasure : CardDef := SEA.SEA_247
private def gold : CardDef := DYN.DYN_243

private def hero (thief : Bool) : CardDef :=
  { id := ⟨if thief then "treasure-fixture-thief" else "treasure-fixture-hero"⟩
    front := { name := if thief then "Thief fixture" else "Young hero fixture"
               types := [.hero], subtypes := [.young], life := some 30, intellect := some 4
               supertypes := if thief then [.class_ .thief] else [.generic] } }

private def strike : CardDef :=
  { id := ⟨"treasure-fixture-strike"⟩
    front := { name := "Fixture attack", types := [.action], subtypes := [.attack]
               power := some 4, cost := some { actionPoints := 1 }, defense := some 3 } }

private def activateIsland (s : GameState) (gold : Nat) : GameState :=
  { s with nextId := s.nextId + 1, treasureIsland := some { source := ⟨s.nextId⟩, gold } }

private def sharedGold (s : GameState) : Nat :=
  (s.treasureIsland.map (·.gold)).getD 0

private def board (cards : List CardDef) (stock : Option Nat := some 0) : GameState :=
  let initial : GameState :=
    { config := .ccDuel, cards := ⟨[treasure, gold, hero true, hero false, strike] ++ cards⟩,
      turn := 3, active := some payer, turnOrder := [payer, opponent],
      phase := .actionPhase, pending := [.priority payer 0] }
  let ready := ((initial.setLife payer 30).setLife opponent 30).setPool payer
    { actionPoints := 5, resources := 10 }
  (stock.map (activateIsland ready)).getD ready

private def act (kind : ActionKind) : Action := ⟨.player payer, kind⟩

private def setup (format : Format) (product : Option SetCode) (present : Bool) : Option Bool := do
  let db := (board []).cards
  let deck : DeckList := { hero := (hero false).id, pool := List.replicate 30 strike.id }
  let cfg : GameConfig := { format, limitedSet := product }
  let s ← GameState.initial cfg db [deck, deck]
  let clean := s.treasureIsland.all fun island => s.obj? island.source == none &&
    (s.locate island.source).isNone && island.source.n < s.nextId
  let illegal := { deck with pool := treasure.id :: deck.pool }
  return treasure.wfBool && s.treasureIsland.isSome == present && sharedGold s == 0 && clean &&
    s.pending == [.chanceFirstPlayer] && s.physIds.length == 62 &&
    !(knownCardNames s).contains "Treasure Island" && (GameState.initial cfg db [illegal, deck]).isNone

#guard [Format.sealed, .draft, .blitz].all fun f => setup f (some ⟨"SEA"⟩) true == some true
#guard setup .sealed none false == some true
#guard setup .sealed (some ⟨"ROS"⟩) false == some true

private def divvy (isThief : Bool) (stock : Option Nat) : Option Bool := do
  let card := SEA.SEA_144_B
  let (s, _) ← placeCard (board [card] stock) payer .hero (hero isThief)
  let (s, hand) ← placeInHand s payer card
  let done ← runActions s (act (.playCard hand) :: passBoth)
  let amount := stock.getD 0
  let taken := if isThief then amount else (amount + 1) / 2
  return card.wfBool && sharedGold done == amount - taken && done.treasureIsland.isSome == stock.isSome &&
    done.controlledGoldCount payer == taken && done.controlledGoldCount opponent == 0

#guard [none, some 0, some 4, some 5].all fun stock =>
  [false, true].all fun thief => divvy thief stock == some true

private def attack (s : GameState) (card : CardDef) : Option GameState := do
  let (s, hand) ← placeInHand s payer card
  runActions s (act (.playCard hand) :: passBoth)

private def findTreasureTrigger (s : GameState) : Option PendingTrigger :=
  s.pendingTriggers.find? (·.sourceLki.types.contains .macro)

private def firstAttack (alreadyAttacked : Bool) (stock : Option Nat) : Option Bool := do
  let s := board [] stock
  let s := if alreadyAttacked then { s with attackRecipientsThisTurn := [opponent] } else s
  let onAttack ← attack s strike
  let expected := stock.isSome && !alreadyAttacked
  let resolved ← if expected then resolveSingleTrigger onAttack else some onAttack
  return (findTreasureTrigger onAttack).any (·.controller == payer) == expected &&
    sharedGold onAttack == stock.getD 0 &&
    sharedGold resolved == stock.getD 0 + (if expected then 1 else 0)

#guard [none, some 0, some 2].all fun stock =>
  [false, true].all fun already => firstAttack already stock == some true

private def combatDamage : Option Bool := do
  let opening ← attack (board [] (some 2)) strike
  let funded ← resolveSingleTrigger opening
  let defense ← runActions funded passBoth
  let damage ← runActions defense ([⟨.player opponent, .defendDone⟩] ++ passBoth ++ passBoth)
  let claimed ← resolveSingleTrigger damage
  return (findTreasureTrigger damage).any (·.controller == payer) && damage.lifeOf opponent == 26 &&
    sharedGold funded == 3 && sharedGold damage == 3 && sharedGold claimed == 0 &&
    claimed.controlledGoldCount payer == 3

#guard combatDamage == some true

private def simultaneousAttackTriggers : Option Bool := do
  let card := SEA.SEA_155_R
  let attacking ← attack (board [card] (some 1)) card
  let island ← findTreasureTrigger attacking
  let expedition ← attacking.pendingTriggers.find? (·.id != island.id)
  let stacked ← runActions attacking [act (.pickTriggerStart payer), act (.pickTrigger island.id),
    act (.pickTrigger expedition.id)]
  let response ← runActions stacked passBoth
  let accepted ← runActions response [act (.pickMode 0)]
  let added ← runActions accepted passBoth
  return attacking.pendingTriggers.length == 2 && sharedGold attacking == 1 &&
    sharedGold accepted == 2 && sharedGold added == 3

#guard simultaneousAttackTriggers == some true

private def dealing (target : PlayerId) (damage : Nat) (stock : Option Nat) : Option Bool := do
  let spell : CardDef :=
    { id := ⟨"treasure-fixture-spell"⟩
      front := { name := "Fixture damage spell", types := [.instant], cost := some {},
                 playEffect := some { body := .prim (.dealDamage .arcane (.seated target) (.const damage)) } } }
  let (s, hand) ← placeInHand (board [spell] stock) payer spell
  let hit ← runActions s (act (.playCard hand) :: passBoth)
  let shouldTrigger := target == opponent && damage > 0 && stock.isSome
  let finished ← if shouldTrigger then resolveSingleTrigger hit else some hit
  let count := if shouldTrigger then min damage (stock.getD 0) else 0
  return (findTreasureTrigger hit).isSome == shouldTrigger &&
    sharedGold hit == stock.getD 0 && sharedGold finished == stock.getD 0 - count &&
    finished.controlledGoldCount payer == count && finished.controlledGoldCount opponent == 0

#guard [payer, opponent].all fun target => [0, 1, 7].all fun damage =>
  [none, some 0, some 5].all fun stock => dealing target damage stock == some true

private def expedition (card : CardDef) (accept : Bool) : Option Bool := do
  let s := board [card] (some 2)
  let onAttack ← attack { s with attackRecipientsThisTurn := [opponent] } card
  let choosing ← resolveSingleTrigger onAttack
  let final ← runActions choosing [act (.pickMode (if accept then 0 else 1))]
  return card.wfBool && (findTreasureTrigger onAttack).isNone &&
    sharedGold final == 2 + (if accept then 1 else 0)

#guard [SEA.SEA_155_R, SEA.SEA_156_R, SEA.SEA_157_R, SEA.SEA_158_R].all fun card =>
  [false, true].all fun accept => expedition card accept == some true

private def takeOne (card : CardDef) (isThief : Bool) (accept : Bool) : Option Bool := do
  let (s, _) ← placeCard (board [card] (some 2)) payer .hero (hero isThief)
  let [Ability.triggered trigger _ _ _ effect] := card.front.abilities | none
  let pending := { s with pending := [.run payer ⟨0⟩ false [] [effect.body]] }
  let (choice, _) ← (advance 64 pending []).toOption
  let settled ← runActions choice [act (.pickMode (if accept then 0 else 1))]
  return (trigger == .onAttack || trigger == .onDefend) && card.wfBool &&
    sharedGold settled == 2 - (if accept then 1 else 0) &&
    settled.controlledGoldCount payer == (if accept && isThief then 1 else 0)

#guard [SEA.SEA_151_Y, SEA.SEA_172_R].all fun card => [false, true].all fun thief =>
  [false, true].all fun accept => takeOne card thief accept == some true

private def course (card : CardDef) (ordinal : Nat) (before : Nat) (accept : Bool) : Option Bool := do
  let (s, hand) ← placeInHand (board [card] (some 2)) payer card
  let ready := { s with attacksThisTurn := List.replicate before payer, attackRecipientsThisTurn := [opponent] }
  let choice ← runActions ready (act (.playCard hand) :: passBoth)
  let resolved ← runActions choice [act (.pickMode (if accept then 0 else 1))]
  let attacked ← attack resolved strike
  let link ← attacked.combat.bind CombatChain.activeLink?
  return card.wfBool && (resolved.poolOf payer).actionPoints == 5 &&
    sharedGold attacked == 2 + (if accept then 1 else 0) &&
    link.turnAttackOrdinal == before + 1 &&
    linkAttackPower attacked link == 4 + (if ordinal == before + 1 then 3 else 0)

#guard [(SEA.SEA_173_R, 1), (SEA.SEA_174_Y, 2), (SEA.SEA_175_B, 3)].all fun (card, ordinal) =>
  [0, 1, 2, 3].all fun before => [false, true].all fun accept => course card ordinal before accept == some true

end FabTest.TreasureIsland

module

import FabCards.DTD
import FabCards.HNT
import FabCards.HVY
import FabCards.PEN
import FabTest.CruSimulationFixtures
meta import FabCards.DTD
meta import FabCards.HNT
meta import FabCards.HVY
meta import FabCards.PEN
meta import FabTest.CruSimulationFixtures

namespace FabTest.TargetedCombatReactionSimulations

open Fab FabCards FabTest.CruSimulationFixtures

private def guardAttack := WTR.WTR_203_R
private def nonAttack := WTR.WTR_220_B
private def gold := DYN.DYN_243
private def agility := HVY.HVY_240
private def vigor := TCC.TCC_107
private def courage := DTD.DTD_232
private def dagger := WTR.WTR_078
private def sword := CRU.CRU_079

private def defensiveCard : CardDef := {
  id := ⟨"fixture-combat-heavy-defense"⟩
  front := { name := "Test heavy block", types := [.block], defense := some 20 } }

private def attackCard (id : String) (supertypes : List Supertype) : CardDef := {
  id := ⟨id⟩
  front := { name := id, types := [.action], subtypes := [.attack]
             cost := some { actionPoints := 1 }, power := some 5, defense := some 3, supertypes } }

private def warrior := attackCard "Test warrior attack" [.class_ .warrior]
private def lightWarrior := attackCard "Test light warrior attack" [.class_ .warrior, .talent .light]

private def board (cards : List CardDef) (players : List PlayerId := [payer, opponent]) : GameState :=
  let config := if players.length == 2 then GameConfig.ccDuel else
    { GameConfig.ccDuel with format := .upf, mode := .upf players.length }
  let s : GameState := {
    config, cards := ⟨[guardAttack, nonAttack, warrior, lightWarrior, defensiveCard, gold,
      agility, vigor, courage, dagger, sword] ++ cards⟩,
    active := some payer, turn := 5, phase := .actionPhase, turnOrder := players, pending := [.priority payer 0] }
  (players.foldl (fun state player => state.setLife player 30) s).setPool payer
    { actionPoints := 3, resources := 12 }

private def act (kind : ActionKind) : Action := ⟨.player payer, kind⟩
private def other (kind : ActionKind) : Action := ⟨.player opponent, kind⟩

private def attackFromHand (s : GameState) (card : CardDef) : Option GameState := do
  let (s, id) ← placeInHand s payer card
  runActions s (act (.playCard id) :: passBoth ++ passBoth)

private def reacting (s : GameState) (defender : Option ObjId := none) : Option GameState :=
  runActions s (defender.toList.map (other ∘ .defendCard) ++ [other .defendDone] ++ passBoth)

private def resolveReaction (s : GameState) (id : ObjId) : Option GameState :=
  runActions s (act (.playCard id) :: passBoth)

private def power (s : GameState) : Nat :=
  ((s.combat.bind CombatChain.activeLink?).map (linkAttackPower s)).getD 0

private def engagement (card token : CardDef) (bonus : Nat) (defendingAttack remove : Bool) : Option Bool := do
  let (s, inHand) ← placeInHand (board [card]) payer card
  let (s, block) ← placeInHand s opponent (if defendingAttack then guardAttack else nonAttack)
  let ready ← (attackFromHand s warrior).bind (fun state => reacting state (some block))
  let current ← ready.combat.bind CombatChain.activeLink?
  let played ← runActions ready [act (.playCard inHand)]
  let (changed, _) ← if remove then do
    let defender ← current.defending.head?
    moveObj played defender (.player opponent .graveyard) .top false
    else some (played, block)
  let done ← runActions changed passBoth
  return power done == 5 + bonus &&
    controlledPermanentCount done payer token.id == (if defendingAttack && !remove then 1 else 0)

#guard [(HVY.HVY_115_R, agility, 3), (HVY.HVY_116_Y, agility, 2), (HVY.HVY_117_B, agility, 1),
  (HVY.HVY_118_R, vigor, 3), (HVY.HVY_119_Y, vigor, 2), (HVY.HVY_120_B, vigor, 1)].all
    fun (card, token, bonus) => [false, true].all fun attacks =>
      [false, true].all fun remove => engagement card token bonus attacks remove == some true

private def cutDeck (card : CardDef) (bonus : Nat) (empty fromArsenal : Bool) : Option Bool := do
  let start := board [card]
  let (s, drawn) ← if empty then some (start, ⟨0⟩) else placeCard start payer .deck defensiveCard
  let (s, payment) ← placeCard s payer (if fromArsenal then .arsenal else .hand) nonAttack
  let (s, id) ← placeInHand s payer card
  let (s, defender) ← placeInHand s opponent guardAttack
  let ready ← (attackFromHand s warrior).bind (fun state => reacting state (some defender))
  let choosing ← resolveReaction ready id
  let chosen ← runActions choosing [act (.pickShuffleCard (some payment)), act (.pickShuffleCard none)]
  let deck := chosen.zone (.player payer .deck)
  return power chosen == 5 + bonus && deck.length == 1 && (chosen.locate payment).isNone &&
    deck.any (fun card => (chosen.cardDefOf? card).any (·.id == nonAttack.id)) &&
    (empty || ((chosen.locate drawn).isNone &&
      (chosen.zone (.player payer .hand)).any (fun card => (chosen.cardDefOf? card).any (·.id == defensiveCard.id))))

#guard [(HVY.HVY_106_R, 3), (HVY.HVY_107_Y, 2), (HVY.HVY_108_B, 1)].all fun (card, bonus) =>
  [false, true].all fun empty => [false, true].all fun arsenal => cutDeck card bonus empty arsenal == some true

private def restriction (card : CardDef) (bonus : Nat) (wager needsMet : Bool) : Option Bool := do
  let (s, id) ← placeInHand (board [card]) payer card
  let (s, defender) ← placeInHand s opponent (if needsMet && !wager then guardAttack else nonAttack)
  let ready ← (attackFromHand s warrior).bind (fun state => reacting state (some defender))
  let ready := if wager && needsMet then (execPrim ready payer id [] (.wager .currentAttack (.tokens [gold.id]))).1
    else ready
  if !needsMet then
    return !(legalActions ready).contains (act (.playCard id))
  let done ← resolveReaction ready id
  return power done == 5 + bonus && (legalActions ready).contains (act (.playCard id))

#guard [(HVY.HVY_109_R, 5), (HVY.HVY_110_Y, 4), (HVY.HVY_111_B, 3)].all fun (card, bonus) =>
  [false, true].all fun met => restriction card bonus false met == some true
#guard [(HVY.HVY_112_R, 3), (HVY.HVY_113_Y, 2), (HVY.HVY_114_B, 1)].all fun (card, bonus) =>
  [false, true].all fun met => restriction card bonus true met == some true

private def wager (card : CardDef) (accept hit : Bool) : Option Bool := do
  let (s, id) ← placeInHand (board [card]) payer card
  let (s, block) ← placeInHand s opponent defensiveCard
  let started ← runActions s (act (.playCard id) :: passBoth)
  let choice ← resolveSingleTrigger started
  let defending ← runActions choice (act (.pickMay accept) :: passBoth)
  let declarations := if hit then [] else [other (.defendCard block)]
  let damaged ← runActions defending (declarations ++ [other .defendDone] ++ passBoth ++ passBoth)
  let done ← if accept then resolveSingleTrigger damaged else some damaged
  return controlledPermanentCount done (if hit then payer else opponent) gold.id == (if accept then 1 else 0) &&
    controlledPermanentCount done (if hit then opponent else payer) gold.id == 0

#guard [HVY.HVY_216_R, HVY.HVY_217_Y, HVY.HVY_218_B].all fun card =>
  [false, true].all fun accept => [false, true].all fun hit => wager card accept hit == some true

private def resounding (card : CardDef) (bonus : Nat) (light charged : Bool) : Option Bool := do
  let base := { (board [card]) with chargedThisTurn := if charged then [payer] else [] }
  let (s, id) ← placeInHand base payer card
  let ready ← (attackFromHand s (if light then lightWarrior else warrior)).bind (fun state => reacting state)
  if !light then return !(legalActions ready).contains (act (.playCard id))
  let done ← resolveReaction ready id
  return power done == 5 + bonus && controlledPermanentCount done payer courage.id == (if charged then 1 else 0)

#guard [(DTD.DTD_069_R, 3), (DTD.DTD_070_Y, 2), (DTD.DTD_071_B, 1)].all fun (card, bonus) =>
  [false, true].all fun light => [false, true].all fun charged => resounding card bonus light charged == some true

private def attackWeapon (s : GameState) (id : ObjId) : Option GameState := do
  let defending ← runActions s (act (.attackWeapon id) :: passBoth ++ passBoth)
  reacting defending

private def toPoint (card : CardDef) (bonus : Nat) (marked : Bool) : Option Bool := do
  let (s, weapon) ← placeCard (board [card]) payer .weapon dagger
  let (s, id) ← placeInHand s payer card
  let ready ← attackWeapon s weapon
  let stacked ← runActions ready [act (.playCard id)]
  let state := if marked then markPlayer stacked opponent else stacked
  let done ← runActions state passBoth
  return power done == power ready + bonus + (if marked then 1 else 0)

#guard [(HNT.HNT_199_R, 3), (HNT.HNT_200_Y, 2), (HNT.HNT_201_B, 1)].all fun (card, bonus) =>
  [false, true].all fun marked => toPoint card bonus marked == some true

private def craftsmanship (card : CardDef) (bonus : Nat) (activeSharpened : Bool) : Option Bool := do
  let (s, weapon) ← placeCard (board [card]) payer .weapon sword
  let (s, offhand) ← placeCard s payer .weapon sword
  let (s, id) ← placeInHand s payer card
  let sharpened := if activeSharpened then weapon else offhand
  let prepared := (execPrim s payer id [] (.sharpen (.declared sharpened))).1
  let ready ← attackWeapon prepared weapon
  let done ← resolveReaction ready id
  return power done == power ready + bonus + (if activeSharpened then 1 else 0) &&
    ((done.obj? weapon).map (·.counterCount .plusOnePower)).getD 0 == (if activeSharpened then 2 else 0) &&
    ((done.obj? offhand).map (·.counterCount .plusOnePower)).getD 0 == (if activeSharpened then 0 else 1)

#guard [(PEN.PEN_051_R, 4), (PEN.PEN_052_Y, 3), (PEN.PEN_053_B, 2)].all fun (card, bonus) =>
  [false, true].all fun sharpened => craftsmanship card bonus sharpened == some true

private def hulk (card : CardDef) (thirdLife : Int) : Option Bool := do
  let third : PlayerId := ⟨2⟩
  let s := ((board [card] [payer, opponent, third]).setLife payer 15).setLife third thirdLife
  let (s, id) ← placeInHand s payer card
  let paid ← runActions s [act (.playCard id), act ((AttackTarget.hero opponent).selection)]
  let printed := (card.front.cost.getD {}).resources
  return (paid.poolOf payer).resources == 12 - (printed - (if thirdLife > 15 then 1 else 0))

#guard [PEN.PEN_291_R, PEN.PEN_292_Y, PEN.PEN_293_B].all fun card =>
  [14, 15, 16].all fun life => hulk card life == some true

end FabTest.TargetedCombatReactionSimulations

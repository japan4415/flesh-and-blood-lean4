module

import FabCards.HNT
import FabTest.CruSimulationFixtures
meta import FabCards.HNT
meta import FabTest.CruSimulationFixtures

namespace FabTest.AnaphylacticShock

open Fab FabCards FabTest.CruSimulationFixtures

private def leader : CardDef := {
  id := ⟨"Shock Hero"⟩, front := {
    name := "Fixture Hero", types := [.hero], life := some 30, intellect := some 4 } }
private def companion : CardDef := {
  id := ⟨"Shock Ally"⟩, front := {
    name := "Fixture Ally", types := [.action], subtypes := [.ally], life := some 3 } }
private def weapon : CardDef := {
  id := ⟨"Shock Weapon"⟩, front := {
    name := "Fixture Weapon", types := [.weapon], subtypes := [.sword], power := some 2 } }
private def trap := HNT.HNT_016_B
private def third : PlayerId := ⟨2⟩

private def shock : Option Bool := do
  let setup : GameState := {
    config := { format := .upf, mode := .upf 3 }, cards := ⟨[leader, companion, weapon, trap]⟩,
    active := some payer, turn := 4, phase := .actionPhase, turnOrder := [third, payer, opponent],
    pending := [.priority payer 0] }
  let s := ((setup.setLife payer 30).setLife opponent 30).setLife third 30
  let (s, _own) ← placeCard s payer .hero leader
  let (s, first) ← placeCard s opponent .hero leader
  let (s, unaffected) ← placeCard s third .hero leader
  let (s, blade) ← placeCard s third .weapon weapon
  let (s, ally) ← placeCard s opponent .permanent companion
  let (s, protectedAlly) ← placeCard s third .permanent companion
  let (s, wrongRecipient) ← placeCard s third .permanent companion
  let (s, card) ← placeInHand s payer trap
  let (s, proxy) ← addObject s .combatChain {
    kind := .attackProxy ally none, owner := opponent, controller := opponent, timestamp := ⟨0⟩ } .top
  let s := applyResolvedDamage s payer .arcane 1 (some (opponent, first))
  let s := applyResolvedDamage s payer .physical 2 (some (opponent, proxy))
  let s := applyResolvedDamage s payer .physical 2 (some (opponent, proxy))
  let s := applyResolvedDamage s payer .physical 2 (some (third, blade))
  let s := applyResolvedDamage s payer .arcane 0 (some (third, protectedAlly))
  let s := applyResolvedDamage s opponent .arcane 1 (some (third, wrongRecipient))
  let s := applyDamageBatchLosses s {
    controller := third, source := protectedAlly, kind := .arcane, remaining := [], settled := [(payer, 1), (opponent, 0)] }
  let played ← runActions s [⟨.player payer, .playCard card⟩,
    ⟨.player payer, .pass⟩, ⟨.player opponent, .pass⟩]
  let (done, events) ← (step 64 played ⟨.player third, .pass⟩).toOption
  let losses := events.filter fun
    | .lifeLost .. | .livingCardLostLife .. => true
    | _ => false
  return trap.wfBool && done.lifeOf opponent == 28 && done.lifeOf third == 30 &&
    !(s.livingSourcesDamagingHeroesThisTurn.contains (unaffected, payer)) &&
    !(s.livingSourcesDamagingHeroesThisTurn.contains (blade, payer)) &&
    (livingPermanent? done ally).any (·.2 == 2) &&
    (livingPermanent? done protectedAlly).any (·.2 == 2) &&
    (livingPermanent? done wrongRecipient).any (·.2 == 3) &&
    losses == [.lifeLost opponent 1, .livingCardLostLife ally 1, .livingCardLostLife protectedAlly 1]

#guard shock == some true

end FabTest.AnaphylacticShock

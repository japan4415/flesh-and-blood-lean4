module

import FabCards.MPG
import FabTest.CruSimulationFixtures
meta import FabCards.MPG
meta import FabTest.CruSimulationFixtures

namespace FabTest.MpgCaptainOfTheGuard

open Fab FabCards FabTest.CruSimulationFixtures

private def captain := MPG.MPG_127_B

private def attackCard (name : String) (power : Int) (defense : Option Int) : CardDef := {
  id := ⟨name⟩, front := {
    name, types := [.action], subtypes := [.attack], cost := some { actionPoints := 1 },
    power := some power, defense } }

private def attacker := attackCard "Captain test attack" 4 (some 2)
private def high := attackCard "Captain high power defender" 6 (some 3)
private def equal := attackCard "Captain equal power defender" 4 (some 2)
private def missing := attackCard "Captain defender with no defense value" 9 none
private def increase : CardDef := {
  id := ⟨"Captain test power increase"⟩, front := {
    name := "Captain test power increase", types := [.attackReaction], cost := some {},
    playEffect := some { body := .grant (.obj .currentAttack) (.addPower (.const 2)) .thisChainLink } } }

private def setup : GameState :=
  let s : GameState := {
    config := .ccDuel, cards := ⟨[captain, attacker, high, equal, missing, increase]⟩, active := some payer,
    turn := 4, phase := .actionPhase, turnOrder := [payer, opponent], pending := [.priority payer 0] }
  ((s.setLife payer 20).setLife opponent 20).setPool payer { actionPoints := 1 }

private def attacking (action : ActionKind) : Action := ⟨.player payer, action⟩
private def defending (action : ActionKind) : Action := ⟨.player opponent, action⟩

private def actualDefense : Option Bool := do
  let (s, active) ← placeInHand setup payer attacker
  let (s, boost) ← placeInHand s payer increase
  let (s, source) ← placeInHand s opponent captain
  let (s, higher) ← placeInHand s opponent high
  let (s, tied) ← placeInHand s opponent equal
  let ready ← runActions s (attacking (.playCard active) :: passBoth ++ passBoth)
  let blocked ← runActions ready ([defending (.defendCard source), defending (.defendCard higher),
    defending (.defendCard tied), defending .defendDone] ++ passBoth)
  let before ← blocked.combat.bind CombatChain.activeLink?
  let changed ← runActions blocked (attacking (.playCard boost) :: passBoth)
  let after ← changed.combat.bind CombatChain.activeLink?
  return captain.wfBool && linkAttackPower blocked before == 4 && linkTotalDefense blocked before == 9 &&
    linkAttackPower changed after == 6 && linkTotalDefense changed after == 7

private def cannotGainMissingDefense : Option Bool := do
  let add (s : GameState) (p : PlayerId) (card : CardDef) :=
    addObject s .combatChain {
      kind := .card ⟨s.nextId⟩ card.id, owner := p, controller := p, timestamp := ⟨s.nextTimestamp⟩ } .top
  let (s, attack) ← add setup payer attacker
  let (s, source) ← add s opponent captain
  let (s, noDefense) ← add s opponent missing
  let link : ChainLink := {
    linkId := ⟨1⟩, attacker := payer, defender := opponent, attack := some attack,
    attackLki := captureLki s attack payer, defending := [source, noDefense] }
  let s := { s with combat := some { step := .reaction, links := [link] } }
  return cardDefenseOnLink s link source == 3 && cardDefenseOnLink s link noDefense == 0

#guard actualDefense == some true
#guard cannotGainMissingDefense == some true

end FabTest.MpgCaptainOfTheGuard

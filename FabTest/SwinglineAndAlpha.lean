module

import FabCards.PEN
import FabTest.CruSimulationFixtures
meta import FabCards.PEN
meta import FabTest.CruSimulationFixtures

namespace FabTest.SwinglineAndAlpha

open Fab FabCards FabTest.CruSimulationFixtures

private def hero (name : String) (class_ : ClassType) : CardDef :=
  { id := ⟨name⟩
    front := { name, types := [.hero], supertypes := [.class_ class_], life := some 40 } }

private def attack (name : String) (power : Int) (goAgain : Bool := false) : CardDef :=
  { id := ⟨name⟩
    front := {
      name, types := [.action], subtypes := [.attack], power := some power, defense := some 3
      cost := some { actionPoints := 1 }, keywords := if goAgain then [.goAgain] else [] } }

private def ally : CardDef :=
  { id := ⟨"Ranger trap test ally"⟩
    front := { name := "Ranger trap test ally", types := [.action], subtypes := [.ally], life := some 5 } }

private def board (cards : List CardDef) : GameState :=
  let s : GameState := {
    config := .ccDuel, cards := ⟨cards⟩, active := some payer, turn := 4
    phase := .actionPhase, turnOrder := [payer, opponent], pending := [.priority payer 0] }
  ((s.setLife payer 40).setLife opponent 40).setPool payer { resources := 3, actionPoints := 1 }

private def act (kind : ActionKind) : Action := ⟨.player payer, kind⟩
private def defAct (kind : ActionKind) : Action := ⟨.player opponent, kind⟩

private def playTrap (frail ownHero : Bool) : Option Bool := do
  let (card, token) := if frail then (PEN.PEN_087_B, OUT.OUT_235) else (PEN.PEN_088_B, WTR.WTR_225)
  let ours := hero "Ranger trap own hero" .ranger
  let theirs := hero "Ranger trap opposing hero" .warrior
  let (s, _) ← placeCard (board [card, token, ours, theirs]) payer .hero ours
  let (s, _) ← placeCard s opponent .hero theirs
  let (s, trap) ← placeInHand s payer card
  let who := if ownHero then payer else opponent
  let them := if ownHero then opponent else payer
  let done ← runActions s ([act (.playCard trap), act (.pickHeroTarget who)] ++ passBoth)
  return card.wfBool && controlledPermanentCount done who token.id == 1 &&
    controlledPermanentCount done them token.id == 0 && (done.poolOf payer).actionPoints == 1

#guard [false, true].all fun frail => [false, true].all fun ownHero =>
  playTrap frail ownHero == some true

private def swingline (reduced : Bool) : Option Bool := do
  let card := PEN.PEN_087_B
  let incoming := attack "Frail Swingline incoming attack" 5
  let discard := attack "Frail Swingline discarded card" 2
  let (s, fromHand) ← placeInHand (board [card, incoming, discard]) payer incoming
  let (s, hand) ← placeInHand s payer discard
  let (s, defender) ← placeInHand s opponent card
  let opened ← runActions s (act (.playCard fromHand) :: passBoth ++ passBoth)
  let link ← opened.combat.bind CombatChain.activeLink?
  let source ← link.attack
  let reduction := Frame.run payer source false []
    [.grant .self_ (.addPower (.const (-1))) .thisChainLink]
  let ready ← if reduced then
    ((advance 64 { opened with pending := reduction :: opened.pending } []).toOption).map Prod.fst
    else some opened
  let blocked ← runActions ready [defAct (.defendCard defender), defAct .defendDone]
  let done ← if reduced then resolveSingleTrigger blocked else some blocked
  return blocked.pendingTriggers.length == (if reduced then 1 else 0) &&
    (done.locate hand).isNone == reduced

#guard [false, true].all fun reduced => swingline reduced == some true

private def sand (withGoAgain targetAlly : Bool) : Option Bool := do
  let card := PEN.PEN_088_B
  let incoming := attack "Quickening Sand incoming attack" 4 withGoAgain
  let ours := hero "Quickening Sand attacker" .warrior
  let theirs := hero "Quickening Sand defender" .ranger
  let (s, attackerHero) ← placeCard (board [card, incoming, ours, theirs, ally]) payer .hero ours
  let (s, _) ← placeCard s opponent .hero theirs
  let (s, creature) ← placeCard s payer .permanent ally
  let (s, fromHand) ← placeInHand s payer incoming
  let (s, defender) ← placeInHand s opponent card
  let opened ← runActions s (act (.playCard fromHand) :: passBoth ++ passBoth)
  let triggered ← runActions opened [defAct (.defendCard defender), defAct .defendDone]
  if !withGoAgain then return triggered.pendingTriggers.isEmpty
  let [trigger] := triggered.pendingTriggers | none
  let selecting ← runActions triggered [act (.pickTriggerStart opponent)]
  let target := if targetAlly then creature else attackerHero
  let other := if targetAlly then attackerHero else creature
  let declared := defAct (.pickTrigger trigger.id none (some target))
  let done ← runActions selecting (declared :: passBoth)
  return (legalActions selecting).contains declared &&
    !(legalActions selecting).contains (defAct (.pickTrigger trigger.id none (some defender))) &&
    (done.obj? target).any Object.tapped && (done.obj? other).any (!·.tapped)

#guard [false, true].all fun withGoAgain => [false, true].all fun targetAlly =>
  sand withGoAgain targetAlly == some true

private def alpha (brute high : Bool) : Option Bool := do
  let card := SUP.SUP_129_Y
  let opposing := hero "Challenge the Alpha test hero" (if brute then .brute else .warrior)
  let large := attack "Challenge the Alpha 6 power card" 6
  let small := attack "Challenge the Alpha 5 power card" 5
  let (s, _) ← placeCard (board [card, opposing, large, small]) opponent .hero opposing
  let (s, highCard) ← placeInHand s opponent large
  let (s, lowCard) ← placeInHand s opponent small
  let (s, fromHand) ← placeInHand s payer card
  let declared ← runActions s (act (.playCard fromHand) :: passBoth)
  let attacking ← if brute then resolveSingleTrigger declared else some declared
  let link ← attacking.combat.bind CombatChain.activeLink?
  let hit ← runActions attacking (passBoth ++ [defAct .defendDone] ++ passBoth ++ passBoth)
  let done ← if brute then do
      let discard ← resolveSingleTrigger hit
      runActions discard [defAct (.pickDiscardCard (if high then highCard else lowCard))]
    else some hit
  return card.wfBool && linkAttackPower attacking link == (if brute then 8 else 6) &&
    done.lifeOf payer == (if brute && high then 38 else 40) &&
    (done.zone (.player opponent .hand)).length == (if brute then 1 else 2)

#guard [false, true].all fun brute => [false, true].all fun high => alpha brute high == some true

end FabTest.SwinglineAndAlpha

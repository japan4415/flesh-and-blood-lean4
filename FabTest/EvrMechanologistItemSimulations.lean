module

import FabCards.EVR
import FabTest.CruSimulationFixtures
meta import FabCards.EVR
meta import FabTest.CruSimulationFixtures

namespace FabTest.EvrMechanologistItemSimulations

open Fab FabTest.CruSimulationFixtures
open FabCards.EVR

private def board (cards : List CardDef) : GameState :=
  let initial : GameState :=
    { config := .ccDuel, cards := ⟨cards⟩, turn := 3, active := some payer,
      turnOrder := [payer, opponent], phase := .actionPhase, pending := [.priority payer 0] }
  ((initial.setLife payer 40).setLife opponent 40).setPool payer { resources := 8, actionPoints := 5 }

private def nonAttack : CardDef :=
  { id := ⟨"Test non-attack for Signal Jammer"⟩
    front := { name := "Test non-attack for Signal Jammer", types := [.action],
               instantTiming := some .offTurn, cost := some { actionPoints := 1 } } }

private def attack : CardDef :=
  { id := ⟨"Test attack for Teklo Pounder"⟩
    front := { name := "Test attack for Teklo Pounder", types := [.action], subtypes := [.attack],
               keywords := [.boost], power := some 4, cost := some { actionPoints := 1 } } }

private def install (s : GameState) (card : CardDef) : Option (GameState × ObjId) := do
  let (holding, played) ← placeInHand s payer card
  let installed ← runActions holding (⟨.player payer, .playCard played⟩ :: passBoth)
  let item ← (installed.zone (.player payer .permanent)).find? fun id =>
    (installed.cardDefOf? id).any (·.id == card.id)
  return (installed, item)

private def steam (s : GameState) (id : ObjId) : Nat :=
  ((s.obj? id).map (·.counterCount .steam)).getD 0

private def dissolution : Option Bool := do
  let (ready, item) ← install (board [EVR_069_Y]) EVR_069_Y
  let one := applyDamageWithPrevention ready payer .physical 1
  let two := applyDamageWithPrevention ready payer .arcane 2
  let opponentHit := applyDamageWithPrevention ready opponent .physical 1
  let cannotPrevent := applyDamageWithPrevention ready payer .arcane 1 (preventable := false)
  let otherShield : ReplacementEffect :=
    { id := 0, source := ⟨999⟩, controller := payer, stage := .prevention,
      action := .shieldPrevent 1 none, optional := false }
  let reduced := applyDamageWithPrevention { ready with activeReplacements := [otherShield] } payer .arcane 2
  let start ← (advance 64 { ready with turn := 5, pending := [.actionPhaseStart payer] } []).toOption.map Prod.fst
  let offered ← resolveSingleTrigger start
  let kept ← runActions offered [⟨.player payer, .pickMode 0⟩]
  let next ← (advance 64 { kept with turn := 7, pending := [.actionPhaseStart payer] } []).toOption.map Prod.fst
  let destroyed ← resolveSingleTrigger next
  return steam ready item == 1 && one.1.lifeOf payer == 40 && two.1.lifeOf payer == 38 &&
    opponentHit.1.lifeOf opponent == 39 && cannotPrevent.1.lifeOf payer == 39 &&
    reduced.1.lifeOf payer == 40 && (kept.zone (.player payer .permanent)).contains item &&
    steam kept item == 0 && (destroyed.zone (.player payer .permanent)).isEmpty

#guard dissolution == some true

private def signal : Option Bool := do
  let (ready, item) ← install (board [EVR_071_B, nonAttack, attack]) EVR_071_B
  let (held, own) ← placeInHand ready payer nonAttack
  let (withAttack, declaredAttack) ← placeInHand held payer attack
  let (other, first) ← placeInHand withAttack opponent nonAttack
  let (both, second) ← placeInHand other opponent nonAttack
  let offTurn := { both with pending := [.priority opponent 0] }
  let played ← runActions offTurn (⟨.player opponent, .playCard first true⟩ :: passBoth.reverse)
  let unjammed := (destroyObject played item).1
  let reset := { played with nonAttackActionsThisTurn := [] }
  return steam ready item == 1 && !canPlayCard both payer own &&
    canPlayCard both payer declaredAttack && canPlayCard offTurn opponent first true &&
    !canPlayCard played opponent second true && canPlayCard unjammed opponent second true &&
    canPlayCard reset payer own

#guard signal == some true

private def micro : Option Bool := do
  let (ready, item) ← install (board [EVR_070_B, attack, nonAttack]) EVR_070_B
  let (stocked, drawn) ← placeCard ready payer .deck attack
  let (stocked, _) ← placeCard stocked payer .deck nonAttack
  let activate (index : Nat) : Action := ⟨.player payer, .activateAbility item index⟩
  let first ← runActions stocked [activate 0]
  let refunded ← resolveSingleTrigger first
  let opt ← runActions refunded (passBoth ++ [⟨.player payer, .optPick false⟩])
  let putBack ← runActions opt (activate 1 :: passBoth)
  let id ← (putBack.zone (.player payer .hand)).head?
  let put ← runActions putBack [⟨.player payer, .handToDeckPick id⟩]
  let banished ← runActions put (activate 2 :: passBoth)
  let restarted ← runActions { banished with activatedThisTurn := [], triggeredThisTurn := [] } [activate 0]
  return first.pendingTriggers.length == 1 && (refunded.poolOf payer).actionPoints == 4 &&
    (opt.zone (.player payer .deck)).head? == some drawn &&
    !(legalActions opt).contains (activate 0) && (put.zone (.player payer .deck)).length == 2 &&
    (banished.zone (.player payer .banished)).length == 1 && (banished.poolOf payer).actionPoints == 2 &&
    restarted.pendingTriggers.length == 1

#guard micro == some true

private def pounder (payment : Bool) : Option Bool := do
  let (ready, item) ← install (board [EVR_072_B, attack, nonAttack]) EVR_072_B
  let armed := updateSingleObject ready item (fun object => object.removeCounterVal .steam 2)
  let (stocked, _) ← placeCard armed payer .deck nonAttack
  let (holding, card) ← placeInHand stocked payer attack
  let played ← runActions holding [⟨.player payer, .playCard card⟩, ⟨.player payer, .pickMay payment⟩]
  let empowered ← if payment then resolveSingleTrigger played else some played
  let cleared ← if payment then resolveSingleTrigger empowered else some empowered
  let attacking ← runActions cleared (passBoth ++ passBoth)
  let link ← attacking.combat.bind CombatChain.activeLink?
  return steam ready item == 3 && played.pendingTriggers.length == (if payment then 1 else 0) &&
    steam empowered item == (if payment then 0 else 1) &&
    (cleared.zone (.player payer .permanent)).contains item == !payment &&
    linkAttackPower attacking link == (if payment then 6 else 4) &&
    !linkHasKeyword attacking link .goAgain

#guard [true, false].all fun payment => pounder payment == some true

end FabTest.EvrMechanologistItemSimulations

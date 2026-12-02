module

import FabCards.SEA
import FabTest.CruSimulationFixtures
meta import FabCards.SEA
meta import FabTest.CruSimulationFixtures

namespace FabTest.HighSeasWateryGraveSimulations

open Fab FabCards FabTest.CruSimulationFixtures

private def filler := WTR.WTR_203_R

private def hero : CardDef :=
  { id := ⟨"fixture-watery-grave-hero"⟩
    front := { name := "Fixture hero", types := [.hero], intellect := some 4, life := some 30 } }

private def instant (name : String) (body : Effect) : CardDef :=
  { id := ⟨name⟩, front := { name, types := [.instant], playEffect := some { body } } }

private def destroyAlly := instant "Fixture destroy ally"
  (.destroyPermanentChoice .controller { subtypes := [.ally] } false .nop .nop)

private def recoverAlly := instant "Fixture recover ally"
  (.prim (.recoverGraveyardCard { subtypes := [.ally] } false))

private def board (cards : List CardDef) : GameState :=
  let s : GameState := {
    config := .ccDuel, cards := ⟨hero :: filler :: destroyAlly :: recoverAlly :: cards⟩
    active := some payer, turn := 5, phase := .actionPhase, turnOrder := [payer, opponent]
    pending := [.priority payer 0] }
  ((s.setLife payer 30).setLife opponent 30).setPool payer { actionPoints := 4, resources := 12 }

private def act (kind : ActionKind) : Action := ⟨.player payer, kind⟩

private def stackOnlyTrigger (s : GameState) : Option GameState := do
  let [trigger] := s.pendingTriggers | none
  runActions s [act (.pickTriggerStart trigger.controller), act (.pickTrigger trigger.id)]

private def allyAttack (card : CardDef) (cost : Nat) (goAgain : Bool) : Option Bool := do
  let (s, id) ← placeCard (board [card]) payer .permanent card
  let paid ← runActions s [act (.activateAbility id 0)]
  let attacking ← runActions paid passBoth
  let link ← attacking.combat.bind CombatChain.activeLink?
  return (paid.poolOf payer).resources == 12 - cost && (paid.poolOf payer).actionPoints == 3 &&
    (paid.obj? id).any (·.tapped) && link.attackSource == some id &&
    linkAttackPower attacking link == (card.front.power.getD 0).toNat &&
    linkHasKeyword attacking link .goAgain == goAgain && !(legalActions paid).contains (act (.activateAbility id 0))

#guard [ (SEA.SEA_052_Y, 6, false), (SEA.SEA_060_Y, 1, true), (SEA.SEA_074_Y, 0, false),
  (SEA.SEA_075_Y, 0, false), (SEA.SEA_076_Y, 1, false), (SEA.SEA_077_Y, 1, false),
  (SEA.SEA_078_Y, 3, false), (SEA.SEA_079_Y, 2, false), (SEA.SEA_263_Y, 0, false) ].all
    fun (card, cost, goAgain) => allyAttack card cost goAgain == some true

private def graveyard (answer : Bool) : Option Bool := do
  let ally := SEA.SEA_074_Y
  let (s, allyId) ← placeCard (board [ally]) payer .permanent ally
  let (s, destroyer) ← placeInHand s payer destroyAlly
  let (s, recovery) ← placeInHand s payer recoverAlly
  let destroyed ← runActions s (act (.playCard destroyer) :: passBoth)
  let buried ← (destroyed.faceUpGraveyardContents payer).find? fun id =>
    (destroyed.cardDefOf? id).any (·.id == ally.id)
  let stacked ← stackOnlyTrigger destroyed
  let saved ← if answer then do
      let choosing ← runActions stacked (act (.playCard recovery) :: passBoth)
      runActions choosing [act (.pickShuffleCard (some buried)), act (.pickShuffleCard none)]
    else some stacked
  let done ← runActions saved passBoth
  let pick := (done.zone (.player payer .hand)).any fun id => (done.cardDefOf? id).any (·.id == ally.id)
  return buried != allyId && !(destroyed.obj? buried).any (·.faceDown) &&
    (done.obj? buried).any (·.faceDown) == !answer && pick == answer &&
    (graveyardTargetChoices done payer { subtypes := [.ally] }).isEmpty

#guard [false, true].all fun answer => graveyard answer == some true

private def nonArenaMove : Option Bool := do
  let ally := SEA.SEA_074_Y
  let discard := instant "Fixture discard ally" (.prim (.discardChoice .controller { subtypes := [.ally] } (.const 1)))
  let (s, source) ← placeInHand (board [ally, discard]) payer discard
  let (s, _) ← placeInHand s payer ally
  let done ← runActions s (act (.playCard source) :: passBoth)
  return done.pendingTriggers.isEmpty &&
    (done.faceUpGraveyardContents payer).any fun id => (done.cardDefOf? id).any (·.id == ally.id)

#guard nonArenaMove == some true

private def cutty : Option Bool := do
  let card := SEA.SEA_076_Y
  let (s, id) ← placeCard (board [card]) payer .permanent card
  let setup := act (.activateAbility id 1)
  let prepared ← runActions s (setup :: passBoth)
  let attacking ← runActions prepared (act (.activateAbility id 0) :: passBoth)
  let link ← attacking.combat.bind CombatChain.activeLink?
  return (prepared.poolOf payer).resources == 11 && (prepared.poolOf payer).actionPoints == 4 &&
    !(legalActions prepared).contains setup && !(prepared.obj? id).any (·.tapped) &&
    linkAttackPower attacking link == (card.front.power.getD 0).toNat + 1

#guard cutty == some true

private def shelly : Option Bool := do
  let card := SEA.SEA_078_Y
  let (s, id) ← placeCard (board [card]) opponent .permanent card
  let (s, strike) ← placeInHand s payer filler
  let (s, defenderId) ← placeInHand s opponent filler
  let announce := act (.playCard strike)
  let attacking ← runActions s ([announce, act ((AttackTarget.hero opponent).selection)] ++ passBoth)
  let opponentAction (kind : ActionKind) : Action := ⟨.player opponent, kind⟩
  let prepared ← runActions attacking ([act .pass, opponentAction (.activateAbility id 1)] ++ passBoth.reverse)
  let defending ← runActions prepared (passBoth ++ [opponentAction (.defendCard defenderId)])
  let link ← defending.combat.bind CombatChain.activeLink?
  return (prepared.obj? id).any (·.tapped) &&
    linkTotalDefense defending link == (filler.front.defense.getD 0).toNat + 1

#guard shelly == some true

private def oysten : Option Bool := do
  let card := SEA.SEA_263_Y
  let gold := DYN.DYN_243
  let (s, _) ← placeCard (board [card, gold]) payer .permanent card
  let (s, destroyer) ← placeInHand s payer destroyAlly
  let destroyed ← runActions s (act (.playCard destroyer) :: passBoth)
  let [first, second] := destroyed.pendingTriggers | none
  let ready ← runActions destroyed [act (.pickTriggerStart payer), act (.pickTrigger first.id),
    act (.pickTrigger second.id)]
  let settled ← runActions ready (passBoth ++ passBoth)
  return controlledPermanentCount settled payer gold.id == 1 &&
    (settled.zone (.player payer .graveyard)).any fun id =>
      (settled.cardDefOf? id).any (·.id == card.id) && (settled.obj? id).any (·.faceDown)

#guard oysten == some true

private def privateGraveyardCard (hasPublic : Bool) : Option Bool := do
  let card := SEA.SEA_074_Y
  let (s, hidden) ← placeCard (board [card]) opponent .graveyard card
  let s := concealCards s [hidden]
  let (s, _) ← if hasPublic then placeCard s opponent .graveyard filler else some (s, hidden)
  let emptyTest : Effect := .banishChosen .opposingHero .graveyard true .any .nop .nop
  let result := interpRunStep s payer hidden false [] [emptyTest] []
  let offered := match result.1.pending with
    | .chooseShuffleCards _ _ ids _ _ _ :: _ => ids.length == 1 && !ids.contains hidden
    | _ => false
  return (randomBanishCostCards s opponent false).length == (if hasPublic then 1 else 0) &&
    countMatchingInZone s opponent .graveyard .any == (if hasPublic then 1 else 0) &&
    offered == hasPublic

#guard [false, true].all fun publicCard => privateGraveyardCard publicCard == some true

private def amulet (card : CardDef) : Option (GameState × ObjId) := do
  let (s, _) ← placeCard (board [card]) payer .hero hero
  let (s, id) ← placeCard s payer .permanent card
  let (s, _) ← placeCard s payer .deck filler
  let (s, _) ← placeCard s payer .deck filler
  let paid ← runActions s [act (.activateAbility id 0)]
  let [grave] := paid.faceUpGraveyardContents payer | none
  let sealed ← resolveSingleTrigger paid
  let done ← runActions sealed passBoth
  return (done, grave)

private def amulets : Option Bool := do
  let (amethyst, first) ← amulet SEA.SEA_189_B
  let (diamond, second) ← amulet SEA.SEA_190_B
  let (opal, third) ← amulet SEA.SEA_192_B
  let (pounamu, fourth) ← amulet SEA.SEA_195_B
  let (ruby, fifth) ← amulet SEA.SEA_196_B
  let (sapphire, sixth) ← amulet SEA.SEA_197_B
  return [(amethyst, first), (diamond, second), (opal, third), (pounamu, fourth), (ruby, fifth), (sapphire, sixth)].all
      (fun (s, id) => (s.obj? id).any (·.faceDown) && (s.obj? id).any (·.concealments == 1)) &&
    amethyst.activeEffects.any (fun effect => effect.target == .nextAttack .any && effect.op == .addPower 2) &&
    (diamond.poolOf payer).actionPoints == 5 && pounamu.lifeOf payer == 32 &&
    (pounamu.poolOf payer).actionPoints == 4 && (sapphire.poolOf payer).actionPoints == 4 &&
    (ruby.poolOf payer).resources == 14 && sapphire.intellectOf payer == 5 &&
    (match opal.pending with | .chooseOpt p _ [_] _ _ :: _ => p == payer | _ => false)

#guard amulets == some true

end FabTest.HighSeasWateryGraveSimulations

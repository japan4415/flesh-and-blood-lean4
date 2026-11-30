module

import FabCards.CRU
import FabCards.ELE
import FabCards.EVR
import FabTest.CruSimulationFixtures
meta import FabCards.CRU
meta import FabCards.ELE
meta import FabCards.EVR
meta import FabTest.CruSimulationFixtures

namespace FabTest.PreparedReactionRestrictionSimulations

open Fab FabTest.CruSimulationFixtures

private def ordinary := FabCards.WTR.WTR_203_R
private def reaction := FabCards.WTR.WTR_215_R

private def bow : CardDef :=
  { id := ⟨"restriction-test-bow"⟩
    front := { name := "Fixture bow", types := [.weapon], subtypes := [.bow, .twoHanded] } }

private def arrow : CardDef :=
  { ordinary with
    id := ⟨"restriction-test-arrow"⟩
    front := { ordinary.front with subtypes := [.attack, .arrow], power := some 2 } }

private def guardian : CardDef :=
  { ordinary with
    id := ⟨"restriction-test-guardian"⟩
    front := { ordinary.front with supertypes := [.class_ .guardian] } }

private def board (card : CardDef) : GameState :=
  let s : GameState :=
    { config := .ccDuel, cards := ⟨[arrow, ordinary, bow, guardian, reaction, card]⟩,
      active := some payer, turn := 4, phase := .actionPhase,
      turnOrder := [payer, opponent], pending := [.priority payer 0] }
  ((s.setLife payer 22).setLife opponent 25).setPool payer { resources := 10, actionPoints := 4 }

private def play (source : ObjId) : Action := ⟨.player payer, .playCard source⟩

private def restriction (card : CardDef) (power : Nat) (fromHand : Bool) : Option Bool := do
  let (s, _) ← placeCard (board card) payer .weapon bow
  let (s, source) ← placeInHand s payer card
  let (s, fired) ← placeCard s payer .arsenal arrow
  let (s, hand) ← placeInHand s opponent reaction
  let (s, arsenal) ← placeCard s opponent .arsenal reaction
  let prepared ← runActions s (play source :: passBoth)
  let attacked ← runActions prepared (play fired :: (passBoth ++ passBoth))
  let link ← attacked.combat.bind CombatChain.activeLink?
  let reacting ← runActions attacked (⟨.player opponent, .defendDone⟩ :: passBoth)
  return linkAttackPower attacked link == power &&
    canPlayCard reacting opponent hand == !fromHand &&
    canPlayCard reacting opponent arsenal == fromHand

#guard [(FabCards.CRU.CRU_135_R, 5), (FabCards.CRU.CRU_136_Y, 4), (FabCards.CRU.CRU_137_B, 3)].all
  fun (card, power) => restriction card power true == some true
#guard [(FabCards.EVR.EVR_091_R, 5), (FabCards.EVR.EVR_092_Y, 4), (FabCards.EVR.EVR_093_B, 3)].all
  fun (card, power) => restriction card power false == some true

private def asunder : Option Bool := do
  let card := FabCards.ELE.ELE_205_B
  let (s, source) ← placeInHand (board card) payer card
  let (s, attack) ← placeInHand s payer guardian
  let (s, first) ← placeInHand s opponent ordinary
  let (s, second) ← placeInHand s opponent reaction
  let (s, retained) ← placeInHand s opponent ordinary
  let prepared ← runActions s (play source :: passBoth)
  let attacked ← runActions prepared (play attack :: (passBoth ++ passBoth))
  let link ← attacked.combat.bind CombatChain.activeLink?
  let hit ← runActions attacked (⟨.player opponent, .defendDone⟩ :: (passBoth ++ passBoth))
  let triggers := hit.pendingTriggers.map fun t => Action.mk (.player payer) (.pickTrigger t.id)
  let choosing ← runActions hit (⟨.player payer, .pickTriggerStart payer⟩ :: (triggers ++ passBoth))
  let paid ← runActions choosing [⟨.player opponent, .pickDiscardCard first⟩,
    ⟨.player opponent, .pickDiscardCard second⟩]
  return linkAttackPower attacked link == 5 && linkHasKeyword attacked link .dominate &&
    paid.zone (.player opponent .hand) == [retained] &&
    (paid.zone (.player opponent .graveyard)).length == 2

#guard asunder == some true

end FabTest.PreparedReactionRestrictionSimulations

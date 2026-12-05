module

import FabCards.ThroughMpa
import FabTest.CruSimulationFixtures
meta import FabCards.ThroughMpa
meta import FabTest.CruSimulationFixtures

namespace FabTest.LaterPackSimulations

open Fab FabTest.CruSimulationFixtures

private def board (resources : Nat := 4) : GameState :=
  let initial : GameState :=
    { config := GameConfig.ccDuel, cards := FabCards.throughMpaDB, turn := 3, active := some payer
      turnOrder := [payer, opponent], phase := .actionPhase, pending := [.priority payer 0] }
  ((initial.setLife payer 30).setLife opponent 30).setPool payer { resources, actionPoints := 3 }

private def playAttack (initial : GameState) (id : CardId) : Option GameState := do
  let card ← initial.cards.find? id
  let (ready, source) ← placeInHand initial payer card
  runActions ready (⟨.player payer, .playCard source⟩ :: passBoth)

private def resolveTrigger (position : GameState) (priorityActions : List Action) : Option GameState := do
  let [trigger] ← some position.pendingTriggers | none
  runActions position
    ([⟨.player payer, .pickTriggerStart payer⟩, ⟨.player payer, .pickTrigger trigger.id⟩] ++ priorityActions)

-- The number of blue cards actually pitched to pay for Battalion Barque controls its live bonus.
private def barque (bothBlue : Bool) : Option Bool := do
  let initial := board 0
  let boat ← initial.cards.find? ⟨"SEA_152_R"⟩
  let blue ← initial.cards.find? ⟨"WTR_205_B"⟩
  let second ← initial.cards.find? (if bothBlue then blue.id else ⟨"WTR_203_R"⟩)
  let (one, firstPitch) ← placeInHand initial payer blue
  let (two, secondPitch) ← placeInHand one payer second
  let (ready, source) ← placeInHand two payer boat
  let attacked ← runActions ready ([⟨.player payer, .playCard source⟩,
    ⟨.player payer, .pitchCard firstPitch⟩, ⟨.player payer, .pitchCard secondPitch⟩] ++ passBoth)
  let link ← attacked.combat.bind CombatChain.activeLink?
  return linkAttackPower attacked link == (if bothBlue then 9 else 7)

#guard [true, false].all fun bothBlue => barque bothBlue == some true

-- Hellbound Assault is moved face up to banishment by its hit trigger and owes Blood Debt.
private def hellbound : Option Bool := do
  let attack ← playAttack board ⟨"IAR_011_R"⟩
  let damage ← runActions attack (passBoth ++ (⟨.player opponent, .defendDone⟩ :: (passBoth ++ passBoth)))
  let banished ← resolveTrigger damage passBoth
  let [card] ← some (banished.zone (.player payer .banished)) | none
  let (ending, events) ← microStep { banished with pending := [.endPhaseStart payer] }
  let (waiting, _) ← (advance 24 ending events).toOption
  let after ← resolveTrigger waiting []
  return (banished.cardDefOf? card).any (fun defn => defn.id == ⟨"IAR_011_R"⟩) &&
    (banished.obj? card).any (fun obj => !obj.faceDown) && after.lifeOf payer == 29

#guard hellbound == some true

-- Feverish Strike and Lab Rat ask about different heroes and recompute their power when a Disease leaves.
private def diseasePower (id : CardId) (infected : PlayerId) (bonus : Nat) : Option Bool := do
  let initial := createTokens board infected ⟨"OUT_234"⟩ 1
  let [token] ← some (initial.zone (.player infected .permanent)) | none
  let combat ← playAttack initial id
  let link ← combat.combat.bind CombatChain.activeLink?
  let cured := (destroyObjToGraveyard combat token).1
  return combat.isInfected infected && !cured.isInfected infected &&
    linkAttackPower combat link == linkAttackPower cured link + bonus

#guard diseasePower ⟨"MPA_036_R"⟩ payer 1 == some true
#guard diseasePower ⟨"MPA_036_R"⟩ opponent 0 == some true
#guard diseasePower ⟨"MPA_040_R"⟩ payer 0 == some true
#guard diseasePower ⟨"MPA_040_R"⟩ opponent 1 == some true

-- A Sigil survives physical damage, then is consumed to prevent the next arcane damage.
private def arcaneShelter (card : CardId) : Option Bool := do
  let defn ← board.cards.find? card
  let (ready, source) ← placeInHand board payer defn
  let entered ← runActions ready (⟨.player payer, .playCard source⟩ :: passBoth)
  let [sigil] ← some (entered.zone (.player payer .permanent)) | none
  let physical := (applyDamageWithPrevention entered payer .physical 2).1
  let arcane := (applyDamageWithPrevention physical payer .arcane 2).1
  return physical.lifeOf payer == 28 && physical.locate sigil == some (.player payer .permanent) &&
    arcane.lifeOf payer == 27 && !(arcane.zone (.player payer .permanent)).contains sigil &&
    (arcane.zone (.player payer .graveyard)).any fun id =>
      (arcane.cardDefOf? id).any (·.id == card)

#guard [⟨"ROS_045_B"⟩, ⟨"ROS_088_B"⟩].all fun card => arcaneShelter card == some true

private def heartWrencher (id : CardId) (accept mech : Bool) : Option Bool := do
  let attack ← board.cards.find? id
  let top ← board.cards.find? (if mech then ⟨"EVO_163_Y"⟩ else ⟨"CRU_192_R"⟩)
  let (withDeck, _) ← placeCard board payer .deck top
  let (ready, hand) ← placeInHand withDeck payer attack
  let paid ← runActions ready [⟨.player payer, .playCard hand⟩, ⟨.player payer, .pickMay accept⟩]
  let attacking ← runActions paid passBoth
  let link ← attacking.combat.bind CombatChain.activeLink?
  return attack.status == .full && linkHasKeyword attacking link .goAgain == (accept && mech) &&
    linkAttackPower attacking link == (attack.front.power.getD 0).toNat &&
    (paid.zone (.player payer .banished)).length == (if accept then 1 else 0) &&
    (paid.zone (.player payer .deck)).length == (if accept then 0 else 1)

#guard [⟨"PEN_075_R"⟩, ⟨"PEN_076_Y"⟩, ⟨"PEN_077_B"⟩].all fun id =>
  heartWrencher id true true == some true && heartWrencher id true false == some true &&
  heartWrencher id false true == some true

end FabTest.LaterPackSimulations

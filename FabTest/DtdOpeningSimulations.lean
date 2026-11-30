module

import FabCards.ThroughDtd
import FabTest.CruSimulationFixtures
meta import FabCards.ThroughDtd
meta import FabTest.CruSimulationFixtures

namespace FabTest.DtdOpeningSimulations

open Fab FabTest.CruSimulationFixtures

private def board (resources : Nat := 6) : GameState :=
  let initial : GameState :=
    { config := GameConfig.ccDuel, cards := FabCards.throughDtdDB, turn := 3, active := some payer
      turnOrder := [payer, opponent], phase := .actionPhase, pending := [.priority payer 0] }
  ((initial.setLife payer 40).setLife opponent 40).setPool payer { resources, actionPoints := 3 }

private def settle (state : GameState) (passes : Bool := true) : Option GameState := do
  if state.pendingTriggers.isEmpty then return state
  let [trigger] ← some state.pendingTriggers | none
  let choose : List Action := [⟨.player payer, .pickTriggerStart payer⟩, ⟨.player payer, .pickTrigger trigger.id⟩]
  runActions state (choose ++ if passes then passBoth else [])

private def play (id : ObjId) : Action := ⟨.player payer, .playCard id⟩

private def power (state : GameState) (link : ChainLink) : Nat := linkAttackPower state link

-- Compare both faces of the pitch-zone condition while the attack is live.
private def yellow (id : CardId) (gainPower : Bool) : Option Bool := do
  let attack ← FabCards.throughDtdDB.find? id
  let yellowCard ← FabCards.throughDtdDB.find? ⟨"WTR_204_Y"⟩
  let (ready, source) ← placeInHand (board) payer attack
  let defending ← runActions ready (play source :: (passBoth ++ passBoth))
  let link ← defending.combat.bind CombatChain.activeLink?
  let (opposing, _) ← placeCard defending opponent .pitch yellowCard
  let (own, pitched) ← placeCard opposing payer .pitch yellowCard
  let (removed, _) ← moveObj own pitched (.player payer .graveyard) .top false
  let base := (attack.front.power.getD 0).toNat
  return power defending link == base && power opposing link == base && power removed link == base &&
    power own link == (if gainPower then base + 2 else base) &&
    linkHasKeyword own link .goAgain == !gainPower &&
    !linkHasKeyword opposing link .goAgain && !linkHasKeyword removed link .goAgain

#guard [⟨"DTD_091_R"⟩, ⟨"DTD_092_Y"⟩, ⟨"DTD_093_B"⟩].all fun id => yellow id false == some true
#guard [⟨"DTD_097_R"⟩, ⟨"DTD_098_Y"⟩, ⟨"DTD_099_B"⟩].all fun id => yellow id true == some true

-- The banishment threshold updates an active attack and expires with the turn.
private def shadow (id : CardId) (gainPower : Bool) : Option Bool := do
  let attack ← FabCards.throughDtdDB.find? id
  let low ← FabCards.throughDtdDB.find? ⟨"WTR_203_R"⟩
  let high ← FabCards.throughDtdDB.find? ⟨"DYN_019_R"⟩
  let (ready, source) ← placeInHand (board) payer attack
  let (waitingHigh, highId) ← placeInHand ready payer high
  let (holding, lowId) ← placeInHand waitingHigh payer low
  let defending ← runActions holding (play source :: (passBoth ++ passBoth))
  let link ← defending.combat.bind CombatChain.activeLink?
  let (below, _) := banishManyObjs defending payer false [lowId]
  let (above, _) := banishManyObjs below payer false [highId]
  let base := (attack.front.power.getD 0).toNat
  return power below link == base && power above link == (if gainPower then base + 1 else base) &&
    !linkHasKeyword below link .overpower && linkHasKeyword above link .overpower == !gainPower

#guard [⟨"DTD_115_R"⟩, ⟨"DTD_116_Y"⟩, ⟨"DTD_117_B"⟩].all fun id => shadow id false == some true
#guard [⟨"DTD_121_R"⟩, ⟨"DTD_122_Y"⟩, ⟨"DTD_123_B"⟩].all fun id => shadow id true == some true

-- Courage is bound to the attack that consumed it and disappears before damage.
private def courage : Option Bool := do
  let token ← FabCards.throughDtdDB.find? ⟨"DTD_232"⟩
  let attack ← FabCards.throughDtdDB.find? ⟨"WTR_203_R"⟩
  let state := createTokens board payer token.id 1
  let [source] ← some (state.zone (.player payer .permanent)) | none
  let (ready, id) ← placeInHand state payer attack
  let pending ← runActions ready [play id]
  let primed ← settle pending
  let defending ← runActions primed (passBoth ++ passBoth)
  let link ← defending.combat.bind CombatChain.activeLink?
  let dealt ← runActions defending (⟨.player opponent, .defendDone⟩ :: (passBoth ++ passBoth))
  return pending.locate source == some (.player payer .permanent) && primed.locate source == none &&
    power defending link == 5 && dealt.lifeOf opponent == 35

#guard courage == some true

-- Frontline armor accumulates a counter only during its controller's end phase.
private def frontline (id : CardId) (slot : ZoneKind) : Option Bool := do
  let equipment ← FabCards.throughDtdDB.find? id
  let (ready, source) ← placeCard board payer slot equipment
  let other := beginEndPhase ready opponent []
  let tick (state : GameState) : Option GameState := do
    let endPhase := beginEndPhase state payer []
    let (choosing, _) ← (advance 64 { endPhase with pending := [.flushTriggers, .resolveStack] } []).toOption
    settle choosing false
  let one ← tick ready
  let two ← tick one
  return other.pendingTriggers.isEmpty && objEffectiveDefense ready source == some 2 &&
    objEffectiveDefense one source == some 1 && objEffectiveDefense two source == some 0 &&
    two.locate source == some (.player payer slot)

#guard [(⟨"DTD_222"⟩, .head), (⟨"DTD_223"⟩, .chest), (⟨"DTD_224"⟩, .arms), (⟨"DTD_225"⟩, .legs)].all
  fun (id, slot) => frontline id slot == some true

end FabTest.DtdOpeningSimulations

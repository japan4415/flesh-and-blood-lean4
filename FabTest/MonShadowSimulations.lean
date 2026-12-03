module

import FabTest.CruSimulationFixtures
meta import FabTest.CruSimulationFixtures

/-! # Monarch Shadow rule simulations -/

namespace FabTest.MonShadowSimulations

open Fab FabTest.CruSimulationFixtures

private def board (cards : List CardDef) : GameState :=
  let ready : GameState :=
    { config := GameConfig.ccDuel, cards := ⟨cards⟩, turn := 2
      turnOrder := [payer, opponent], active := some payer }
  (ready.setLife payer 20).setLife opponent 20

private def beginActionPhase (state : GameState) (player : PlayerId) : Option GameState :=
  let start := { state with
    phase := .startPhase, active := some player, pending := [.actionPhaseStart player] }
  ((advance 64 start []).toOption).map Prod.fst

private def resolveTrigger (state : GameState) : Option GameState := do
  let [trigger] ← some state.pendingTriggers | none
  runActions state ([⟨.player payer, .pickTriggerStart payer⟩,
    ⟨.player payer, .pickTrigger trigger.id⟩] ++ passBoth)

private def debtCard (power : Int) : CardDef :=
  { id := ⟨"simulation-banish-debt-card"⟩
    front := { name := "Test debt attack", types := [.action], subtypes := [.attack]
               power := some power, keywords := [.bloodDebt] } }

-- MON186 creates a mandatory action-phase trigger for its controller each turn.
-- A face-up banished card with Blood Debt then matters in that player's end phase.
private def shackleScenario (power : Int) : Option Bool := do
  let debt := debtCard power
  let aura : CardDef :=
    { id := ⟨"simulation-banish-start-aura"⟩
      front := { name := "Test banishing aura", types := [.token], subtypes := [.aura]
                 abilities := [.triggered .onStartOfActionPhase false none none
                   { body := .prim (.banishTopDeck .controller 1 false) }] } }
  let (withDeck, _) ← placeCard (board [debt, aura]) payer .deck debt
  let ready := (execPrim withDeck payer ⟨0⟩ [] (.createToken .controller aura.id 1)).1
  let [source] ← some (ready.zone (.player payer .permanent)) | none
  let notOurs ← beginActionPhase ready opponent
  let ourTurn ← beginActionPhase ready payer
  let [trigger] ← some ourTurn.pendingTriggers | none
  let resolved ← resolveTrigger ourTurn
  let [banished] ← some (resolved.zone (.player payer .banished)) | none
  let ours ← (microStep { resolved with pending := [.endPhaseStart payer] }).map Prod.fst
  let theirs ← (microStep { resolved with pending := [.endPhaseStart opponent] }).map Prod.fst
  let nextTurn ← beginActionPhase { ours with turn := ours.turn + 2 } payer
  let emptyDeck ← resolveTrigger nextTurn
  return notOurs.pendingTriggers.isEmpty && trigger.source == source &&
    ourTurn.zone (.player payer .banished) == [] && resolved.zone (.player payer .deck) == [] &&
    resolved.zone (.player payer .permanent) == [source] &&
    (resolved.obj? banished).any (fun obj => !obj.faceDown) &&
    resolved.banishedSixPowerThisTurn.contains payer == decide (6 ≤ power) &&
    ours.lifeOf payer == 19 && theirs.lifeOf payer == 20 &&
    emptyDeck.result.isNone && emptyDeck.zone (.player payer .banished) == [banished] &&
    emptyDeck.zone (.player payer .permanent) == [source]

#guard shackleScenario 6 == some true
#guard shackleScenario 5 == some true

-- MON191 derives both base values from distinct printed resource costs in the
-- controller's pitch zone. Variable costs contribute zero to that set.
private def setMassBase (state : GameState) (source : ObjId) : GameState :=
  match state.obj? source with
  | none => state
  | some obj =>
    let costs := (state.zone (.player obj.controller .pitch)).filterMap fun id => do
      let face ← state.objectFace? id
      return (face.cost.map (·.resources)).getD 0
    let value := Int.ofNat (2 * costs.eraseDups.length)
    let effect : ContinuousEffect :=
      { id := state.nextTimestamp, source, controller := obj.controller, target := .obj source
        op := .setBasePower value, timestamp := ⟨state.nextTimestamp⟩ }
    let defense := { effect with id := effect.id + 1, op := .setBaseDefense value }
    { state with
      activeEffects := defense :: effect :: state.activeEffects
      nextTimestamp := state.nextTimestamp + 2 }

private def massScenario : Option Bool := do
  let mass : CardDef :=
    { id := ⟨"simulation-variable-pitch-mass"⟩
      front := { name := "Test variable attack", types := [.action], subtypes := [.attack],
                 keywords := [.bloodDebt] } }
  let costCard (name : String) (cost : Option AssetCost) (factor : Nat := 0) : CardDef :=
    { id := ⟨name⟩
      front := { name, types := [.action], color := some .blue, pitch := some 3
                 cost, xCostFactor := factor } }
  let two := costCard "simulation-pitch-cost-two" (some { resources := 2 })
  let free := costCard "simulation-pitch-cost-zero" (some {})
  let variableCost := costCard "simulation-pitch-variable-cost" (some {}) 2
  let withNoCost := costCard "simulation-pitch-no-cost" none
  let five := costCard "simulation-pitch-cost-five" (some { resources := 5 })
  let (holding, source) ← placeInHand (board [mass, two, free, variableCost, withNoCost, five]) payer mass
  let (rival, _) ← placeCard holding opponent .pitch five
  let (once, _) ← placeCard rival payer .pitch two
  let (twice, _) ← placeCard once payer .pitch two
  let (withFree, _) ← placeCard twice payer .pitch free
  let (withVariable, _) ← placeCard withFree payer .pitch variableCost
  let (withResource, _) ← placeCard withVariable payer .pitch withNoCost
  let (full, last) ← placeCard withResource payer .pitch five
  let (reduced, _) ← moveRuleObj full last (.player payer .deck) .bottom true
  let values (state : GameState) := (setMassBase state source).characteristics source |>.map
    fun chars => (chars.basePower, chars.baseDefense)
  return [rival, once, twice, withFree, withVariable, withResource, full, reduced].map values ==
    ([0, 2, 2, 4, 4, 4, 6, 4] : List Int).map fun n => some (some n, some n)

#guard massScenario == some true

-- MON203–MON205 and MON209–MON211 allow face-up plays from banishment.
-- Debt follows the card's zone at the start of the end phase.
private def debtAttackScenario (power : Int) (cost : Nat) : Option Bool := do
  let base := debtCard power
  let attack := { base with front := { base.front with
    cost := some { actionPoints := 1, resources := cost }, defense := some 3 } }
  let actionPhase := { board [attack] with phase := .actionPhase, pending := [.priority payer 0] }
  let funded := actionPhase.setPool payer { actionPoints := 1, resources := cost + 1 }
  let (banished, source) ← placeCard funded payer .banished attack
  let (rival, other) ← placeCard banished opponent .banished attack
  let permission (player : PlayerId) (id : ObjId) : ContinuousEffect :=
    { id := id.n, source := id, controller := player, target := .obj id, op := .allowBanishedPlay none
      duration := .thisTurn, timestamp := ⟨0⟩ }
  let ready := { rival with activeEffects := [permission payer source, permission opponent other] }
  let hidden := updateSingleObject ready source (fun obj => { obj with faceDown := true })
  let cannotPay := ready.setPool payer { actionPoints := 1, resources := cost - 1 }
  let play : Action := ⟨.player payer, .playCard source⟩
  let rolledBack ← runActions cannotPay [play]
  let before ← (microStep { ready with pending := [.endPhaseStart payer] }).map Prod.fst
  let defending ← runActions ready (play :: (passBoth ++ passBoth))
  let pastDamage ← runActions defending (⟨.player opponent, .defendDone⟩ :: (passBoth ++ passBoth))
  let after ← (microStep { pastDamage with pending := [.endPhaseStart payer] }).map Prod.fst
  return (legalActions ready).contains play && !(legalActions hidden).contains play &&
    !(legalActions rival).contains play && rolledBack.poolOf payer == cannotPay.poolOf payer &&
    rolledBack.locate source == some (.player payer .banished) &&
    (rolledBack.zone .stack).isEmpty && rolledBack.combat.isNone &&
    !canPlayFromBanished ready payer other && before.lifeOf payer == 19 &&
    (defending.poolOf payer).resources == 1 && (defending.poolOf payer).actionPoints == 0 &&
    pastDamage.lifeOf opponent == 20 - power && after.lifeOf payer == 20 &&
    (after.zone (.player payer .banished)).isEmpty && (after.zone (.player opponent .banished)) == [other]

#guard debtAttackScenario 4 1 == some true
#guard debtAttackScenario 3 1 == some true
#guard debtAttackScenario 2 1 == some true
#guard debtAttackScenario 5 2 == some true
#guard debtAttackScenario 4 2 == some true
#guard debtAttackScenario 3 2 == some true

end FabTest.MonShadowSimulations

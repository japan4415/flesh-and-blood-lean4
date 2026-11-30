module

import FabTest.EleFusionFixtures
meta import FabTest.EleFusionFixtures

/-! # Tales of Aria Guardian auras with entry and action-phase effects -/

namespace FabTest.EleGuardianAuraSimulations

open Fab FabTest.CruSimulationFixtures FabTest.EleFusionFixtures

private def board (cards : List CardDef) : GameState :=
  let initial : GameState :=
    { config := GameConfig.ccDuel, cards := ⟨cards⟩, turn := 3, active := some payer
      turnOrder := [payer, opponent], phase := .actionPhase, pending := [.priority payer 0] }
  ((initial.setLife payer 30).setLife opponent 30).setPool payer { resources := 4, actionPoints := 1 }

private def trigger (state : GameState) : Option GameState := do
  let [one] ← some state.pendingTriggers | none
  runActions state ([⟨.player payer, .pickTriggerStart payer⟩, ⟨.player payer, .pickTrigger one.id⟩] ++ passBoth)

private def beginPhase (state : GameState) (player : PlayerId) : Option GameState :=
  let configuration := { state with
    phase := .startPhase, pending := [.actionPhaseStart player], active := some player, turn := state.turn + 1 }
  ((advance 64 configuration []).toOption).map Prod.fst

private def nextAttackPower (state : GameState) (id : ObjId) : Option (GameState × Nat) := do
  let defending ← runActions state (⟨.player payer, .playCard id⟩ :: (passBoth ++ passBoth))
  let link ← defending.combat.bind CombatChain.activeLink?
  let hit ← runActions defending (⟨.player opponent, .defendDone⟩ :: (passBoth ++ passBoth))
  let resolved ← runActions hit passBoth
  return (resolved, linkAttackPower defending link)

-- ELE025–ELE030 create a token on entry only when Fusion was paid. The
-- later destruction and next-attack bonus are independent of the reveal.
private def auraScenario (bonus : Int) (avalanche fused selfTarget : Bool) :
    Option Bool := do
  let chosen := if avalanche && !selfTarget then opponent else payer
  let talent := if avalanche then Talent.ice else .earth
  let token : CardDef :=
    { id := ⟨"simulation-if-fused-entry-token"⟩
      front := { name := "Test on-entry token", types := [.token], subtypes := [.aura] } }
  let later := Effect.seqL
    [.prim (.destroy .self_),
     .grant (.nextCardPlayed .attackAction) (.addPower (.const bonus)) .thisTurn]
  let aura : CardDef :=
    { id := ⟨"simulation-elemental-guardian-aura"⟩
      front := { name := "Test next-turn Guardian aura", types := [.action], subtypes := [.aura],
                 cost := some { actionPoints := 1, resources := 2 }, defense := some 3
                 keywords := [.goAgain],
                 abilities := [.triggered .onStartOfActionPhase false none none { body := later }] } }
  let material : CardDef :=
    { id := ⟨"simulation-talent-reveal-aura-material"⟩
      front := { name := "Test material for aura", types := [.action], supertypes := [.talent talent] } }
  let action : CardDef :=
    { id := ⟨"simulation-action-between-aura-and-attack"⟩
      front := { name := "Test non-attack before bonus", types := [.action],
                 cost := some { actionPoints := 1 }, keywords := [.goAgain] } }
  let strike : CardDef :=
    { id := ⟨"simulation-aura-attacker"⟩
      front := { name := "Test qualifying attack", types := [.action], subtypes := [.attack],
                 cost := some { actionPoints := 1 }, power := some 2, keywords := [.goAgain] } }
  let (holding, id) ← placeInHand (board [aura, material, action, strike, token]) payer aura
  let (withReveal, e) ← placeInHand holding payer material
  let (withAction, utility) ← placeInHand withReveal payer action
  let (withFirst, first) ← placeInHand withAction payer strike
  let (ready, second) ← placeInHand withFirst payer strike
  let (paid, _) ← playWithFusion ready payer id [.talent talent] true (if fused then [e] else [])
  let [layer] ← some (paid.zone .stack) | none
  let info ← paid.layerMeta.get? layer.n
  let responding ← runActions paid [⟨.player payer, .pass⟩]
  let (entered, events) ← (step 64 responding ⟨.player opponent, .pass⟩).toOption
  let source ← events.findSome? fun
    | .moved old permanent .stack (.player owner .permanent) =>
      if old == layer && owner == payer then some permanent else none
    | _ => none
  let entry : PendingTrigger :=
    { id := 0, source, controller := payer, fromArsenal := false
      sourceLki := captureLki entered source payer
      effect := .prim (.createToken (.seated chosen) token.id 1) }
  let resolved ← if info.additionalCostPaid then do
      let queued := queueCardTriggers entered [(entry, false)]
      let (starting, _) ← (advance 64 { queued with pending := .flushTriggers :: queued.pending } []).toOption
      trigger starting
    else some entered
  let otherTurn ← beginPhase resolved opponent
  let turnStart ← beginPhase otherTurn payer
  let ready ← trigger turnStart
  let utilityAction : Action := ⟨.player payer, .playCard utility⟩
  let unspent ← runActions ready (utilityAction :: passBoth)
  let (once, firstPower) ← nextAttackPower unspent first
  let (finished, secondPower) ← nextAttackPower once second
  let tokens (state : GameState) (owner : PlayerId) :=
    (state.zone (.player owner .permanent)).countP fun id =>
      (state.cardDefOf? id).any (·.id == token.id)
  return info.additionalCostPaid == fused && paid.locate e == some (.player payer .hand) &&
    (resolved.poolOf payer).resources == 2 && (resolved.poolOf payer).actionPoints == 1 &&
    tokens resolved chosen == (if fused then 1 else 0) &&
    tokens resolved (if chosen == payer then opponent else payer) == 0 &&
    otherTurn.pendingTriggers.isEmpty && otherTurn.locate source == some (.player payer .permanent) &&
    ready.locate source == none && (ready.zone (.player payer .graveyard)).length == 1 &&
    unspent.activeEffects.length == 1 && once.activeEffects.isEmpty &&
    firstPower == (2 + bonus).toNat && secondPower == 2 &&
    finished.lifeOf opponent == 26 - bonus

#guard [3, 2, 1].all fun bonus => [true, false].all fun avalanche =>
  [true, false].all fun fused => [true, false].all fun selfTarget =>
    auraScenario bonus avalanche fused selfTarget == some true

end FabTest.EleGuardianAuraSimulations

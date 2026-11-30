module

import FabTest.EleFusionFixtures
meta import FabTest.EleFusionFixtures

/-! # Tales of Aria Earth Fusion-gated item activation -/

namespace FabTest.EleEarthAmuletSimulations

open Fab FabTest.CruSimulationFixtures FabTest.EleFusionFixtures

private def board (cards : List CardDef) : GameState :=
  let initial : GameState :=
    { config := GameConfig.ccDuel, cards := ⟨cards⟩, turn := 3, active := some payer
      turnOrder := [payer, opponent], phase := .actionPhase, pending := [.priority payer 0] }
  ((initial.setLife payer 30).setLife opponent 30).setPool payer { actionPoints := 2 }

-- ELE143 requires Earth specifically, then affects a controlled attack
-- action's power and defense until the end of the turn.
private def amulet (talent : Talent) (fused : Bool) : Option Bool := do
  let scope := ModScope.allMatching .controller .attackAction
  let grants := Effect.seqL [
    .grant scope (.addPower (.const 1)) .thisTurn,
    .grant scope (.addDefense (.const 1)) .thisTurn ]
  let item : CardDef :=
    { id := ⟨"simulation-earth-fusion-item"⟩
      front := { name := "Test Earth Fusion item", types := [.action], subtypes := [.item],
                 supertypes := [.talent .earth], keywords := [.goAgain],
                 abilities := [.activated .instant false {} [{ cost := .destroySelf }] none false { body := grants }] } }
  let attack (label : String) : CardDef :=
    { id := ⟨label⟩
      front := { name := label, types := [.action], subtypes := [.attack], power := some 2,
                 defense := some 2, cost := some { actionPoints := 1 } } }
  let first := attack "Test attack with optional reveal before item"
  let second := attack "Test eligible attack and defense characteristics"
  let reveal : CardDef :=
    { id := ⟨"simulation-earth-fusion-item-proof"⟩
      front := { name := "Test selected Fusion talent", types := [.action], supertypes := [.talent talent] } }
  let (holding, id) ← placeInHand (board [item, first, second, reveal]) payer item
  let (withFirst, a) ← placeInHand holding payer first
  let (withSecond, b) ← placeInHand withFirst payer second
  let (ready, proof) ← placeInHand withSecond payer reveal
  let prepared ← runActions ready (⟨.player payer, .playCard id⟩ :: passBoth)
  let source ← (prepared.zone (.player payer .permanent)).head?
  let (paid, es) ← playWithFusion prepared payer a [.talent talent] true (if fused then [proof] else [])
  let attack ← runActions paid (passBoth ++ passBoth)
  let finish ← runActions attack (⟨.player opponent, .defendDone⟩ :: (passBoth ++ passBoth ++ passBoth ++ passBoth))
  let activate := Action.mk (.player payer) (.activateAbility source 0 none)
  let qualifies (state : GameState) :=
    state.turn == ready.turn && talent == .earth && es.contains (.revealed payer proof reveal.id)
  let prior := { finish with turn := finish.turn + 1 }
  let (resolved, used) ← if qualifies finish then do
      let paid ← runActions finish [activate]
      let state ← runActions paid passBoth
      some (state, true)
    else some (finish, false)
  let responding ← runActions resolved (⟨.player payer, .playCard b⟩ :: (passBoth ++ passBoth))
  let link ← responding.combat.bind CombatChain.activeLink?
  let live ← link.attack
  let after := responding.finishTurnEffects
  return (prepared.poolOf payer).actionPoints == 2 && used == (fused && talent == .earth) &&
    !(qualifies prior) && (resolved.locate source).isNone == used &&
    linkAttackPower responding link == (if used then 3 else 2) &&
    objEffectiveDefense responding live == some (if used then 3 else 2) &&
    linkAttackPower after link == 2 && objEffectiveDefense after live == some 2

#guard [.earth, .ice].all fun talent => [true, false].all fun fused => amulet talent fused == some true

end FabTest.EleEarthAmuletSimulations

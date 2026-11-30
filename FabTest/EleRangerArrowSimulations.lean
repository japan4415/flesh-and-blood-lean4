module

import FabTest.EleFusionFixtures
meta import FabTest.EleFusionFixtures

/-! # Tales of Aria arrows with Fusion-dependent combat keywords -/

namespace FabTest.EleRangerArrowSimulations

open Fab FabTest.CruSimulationFixtures FabTest.EleFusionFixtures

private def board (cards : List CardDef) : GameState :=
  let initial : GameState :=
    { config := GameConfig.ccDuel, cards := ⟨cards⟩, turn := 3, active := some payer
      turnOrder := [payer, opponent], phase := .actionPhase, pending := [.priority payer 0] }
  ((initial.setLife payer 30).setLife opponent 30).setPool payer { resources := 2, actionPoints := 1 }

-- ELE053–ELE058 grant exactly one combat keyword when their Fusion cost is
-- paid. The arrow restrictions and the keyword's rules use ordinary actions.
private def arrowKeywordScenario (power : Int) (dominate fused : Bool) : Option Bool := do
  let talent := if dominate then Talent.ice else .lightning
  let keyword := if dominate then KeywordInst.dominate else .goAgain
  let cost := if dominate then 1 else 0
  let grant : Effect := .ifThen .additionalCostPaid (.grant .self_ (.grantKeyword keyword) .thisChainLink) .nop
  let arrow : CardDef :=
    { id := ⟨"simulation-fusion-keyword-arrow"⟩
      front := { name := "Test Fusion arrow", types := [.action], subtypes := [.attack, .arrow],
                 cost := some { resources := cost, actionPoints := 1 }, power := some power,
                 defense := some 3, supertypes := [.class_ .ranger, .talent .elemental],
                 playEffect := some { body := grant } } }
  let bow : CardDef :=
    { id := ⟨"simulation-fusion-arrow-bow"⟩
      front := { name := "Test Ranger bow", types := [.weapon], subtypes := [.bow, .twoHanded] } }
  let proof : CardDef :=
    { id := ⟨"simulation-fusion-arrow-proof"⟩
      front := { name := "Test reveal card for arrow", types := [.action], supertypes := [.talent talent] } }
  let wall : CardDef :=
    { id := ⟨"simulation-fusion-arrow-wall"⟩
      front := { name := "Test arrow defender", types := [.action], defense := some 1 } }
  let (loaded, source) ← placeCard (board [arrow, bow, proof, wall]) payer .arsenal arrow
  let (armed, _) ← placeCard loaded payer .weapon bow
  let (withExtra, illegalArrow) ← placeInHand armed payer arrow
  let (holding, revealCard) ← placeInHand withExtra payer proof
  let (withBlock, first) ← placeInHand holding opponent wall
  let (ready, second) ← placeInHand withBlock opponent wall
  let action := fun id => Action.mk (.player payer) (.playCard id)
  let (paid, events) ← playWithFusion ready payer source [.talent talent] true (if fused then [revealCard] else [])
  let defending ← runActions paid (passBoth ++ passBoth)
  let link ← defending.combat.bind CombatChain.activeLink?
  let blocked ← runActions defending [⟨.player opponent, .defendCard first⟩]
  let another : Action := ⟨.player opponent, .defendCard second⟩
  let finalDefense ← if fused && dominate then some blocked else runActions blocked [another]
  let finished ← runActions finalDefense (⟨.player opponent, .defendDone⟩ :: (passBoth ++ passBoth ++ passBoth))
  let disclosure := events.any fun
    | .revealed player id card => player == payer && id == revealCard && card == proof.id
    | _ => false
  return !(legalActions loaded).contains (action source) &&
    !(legalActions ready).contains (action illegalArrow) && (legalActions ready).contains (action source) &&
    paid.locate revealCard == some (.player payer .hand) && disclosure == fused &&
    (paid.poolOf payer).resources == 2 - cost && link.playedFromArsenal &&
    link.additionalCostPaid == fused && linkHasKeyword defending link keyword == fused &&
    (legalActions blocked).contains another == !(fused && dominate) &&
    (finished.poolOf payer).actionPoints == (if fused && !dominate then 1 else 0) &&
    finished.lifeOf opponent == 30 - power + (if fused && dominate then 1 else 2)

#guard [4, 3, 2].all fun power => [true, false].all fun fused =>
  arrowKeywordScenario power false fused == some true

#guard [5, 4, 3].all fun power => [true, false].all fun fused =>
  arrowKeywordScenario power true fused == some true

end FabTest.EleRangerArrowSimulations

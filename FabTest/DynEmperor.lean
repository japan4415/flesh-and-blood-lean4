module

import FabCards.DYN
import FabCards.ARC
import Fab.Rules.Deck
import FabTest.CruSimulationFixtures
meta import FabCards.DYN
meta import FabCards.ARC
meta import Fab.Rules.Deck
meta import FabTest.CruSimulationFixtures

namespace FabTest.DynEmperor

open Fab FabCards FabTest.CruSimulationFixtures

private def blue := { ARC.ARC_159_R with
  id := ⟨"Emperor Blue Fixture"⟩
  front := { ARC.ARC_159_R.front with color := some .blue } }

private def act (kind : ActionKind) : Action := ⟨.player payer, kind⟩

private def scenario (findCard : Bool) : Option Bool := do
  let emperor := DYN.DYN_001
  let attack := ARC.ARC_159_R
  let game : GameState := {
    config := .ccDuel, cards := ⟨[emperor, attack, blue]⟩,
    active := some payer, turn := 3, phase := .actionPhase, turnOrder := [payer, opponent],
    pending := [.priority payer 0] }
  let ready := ((game.setLife payer 15).setLife opponent 20).setPool payer { actionPoints := 1, resources := 3 }
  let (ready, hero) ← placeCard ready payer .hero emperor
  let (ready, candidate) ← placeCard ready payer .deck attack
  let announced ← runActions ready [act (.activateAbility hero 1)]
  let paid ← runActions announced [act (.pickHeroTarget opponent)]
  let search ← runActions paid passBoth
  let selections := if findCard then [act (.pickShuffleCard (some candidate))] else []
  let done ← runActions search (selections ++ [act (.pickShuffleCard none)])
  let deck := Zone.player payer .deck
  let shuffled ← runActions done [⟨.chance, .shuffleOrder (done.zone deck)⟩]
  return emperor.wfBool && decide (CardAllowedForHero ready.cards emperor attack.id) &&
    !(decide (CardAllowedForHero ready.cards emperor blue.id)) &&
    (paid.combat.map (·.step) == some .layer) && (paid.poolOf payer).resources == 0 &&
    (paid.poolOf payer).actionPoints == 0 && shuffled.cardPlaysThisTurn.isEmpty &&
    (if findCard then
      (shuffled.combat.bind CombatChain.activeLink?).any (fun link =>
        link.attackLki.name == "Command and Conquer" && !link.playedFromHand && link.defender == opponent)
      else shuffled.combat.isNone && shuffled.zone deck == [candidate])

#guard scenario true == some true
#guard scenario false == some true

end FabTest.DynEmperor

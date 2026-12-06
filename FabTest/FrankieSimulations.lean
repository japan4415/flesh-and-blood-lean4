module

import FabCards.LSS
import FabTest.CruSimulationFixtures
meta import FabCards.LSS
meta import FabTest.CruSimulationFixtures

/-!
# Tests: Frankie banishes dying equipment and equips equipment from the graveyard
-/

namespace FabTest.FrankieSimulations

open Fab FabTest.CruSimulationFixtures

private def frankie := FabCards.LSS.LSS_021

private def helm : CardDef :=
  { id := ⟨"frankie-helm"⟩
    front :=
      { name := "Frankie Helm"
        types := [.equipment]
        subtypes := [.head]
        defense := some 0
        cost := some { } } }

private def opponentHero : CardDef :=
  { id := ⟨"frankie-opponent-hero"⟩
    front := { name := "Fixture Hero", types := [.hero], life := some 20, intellect := some 4 } }

private def act (player : PlayerId) (kind : ActionKind) : Action := ⟨.player player, kind⟩

private def board : GameState :=
  let s : GameState := {
    config := .ccDuel, cards := ⟨[frankie, helm, opponentHero]⟩, active := some payer, turn := 4,
    phase := .actionPhase, turnOrder := [payer, opponent], pending := [.priority payer 0] }
  ((s.setLife payer 20).setLife opponent 20).setPool payer { actionPoints := 2, resources := 10 }

private def inZone (s : GameState) (zone : Zone) (id : CardId) : Bool :=
  (s.zone zone).any fun obj =>
    (s.cardDefOf? obj).any fun card => card.id == id

/-- Equipment controlled by Frankie's hero is banished instead of put into a graveyard. -/
private def banishInstead : Option Bool := do
  let (s, _hero) ← placeCard board payer .hero frankie
  let (s, worn) ← placeCard s payer .head helm
  let (after, _) := execPrim s payer ⟨0⟩ [] (.destroy (.declared worn))
  return inZone after (.player payer .banished) helm.id &&
    !inZone after (.player payer .graveyard) helm.id

/-- Frankie's action equips a head equipment from the graveyard. -/
private def equipFromGraveyard : Option Bool := do
  let (s, hero) ← placeCard board payer .hero frankie
  let (s, dead) ← placeCard s payer .graveyard helm
  let activated ← runActions s [act payer (.activateAbility hero 0 (some dead) none)]
  let done ← runActions activated (passBoth ++ passBoth)
  return inZone done (.player payer .head) helm.id

#guard banishInstead == some true
#guard equipFromGraveyard == some true

end FabTest.FrankieSimulations

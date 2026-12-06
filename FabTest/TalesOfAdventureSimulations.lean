module

import FabCards.LSS
import FabTest.CruSimulationFixtures
meta import FabCards.LSS
meta import FabTest.CruSimulationFixtures

/-!
# Tests: Tales of Adventure gives each other hero a token and creates Copper, Silver, Gold
-/

namespace FabTest.TalesOfAdventureSimulations

open Fab FabTest.CruSimulationFixtures

private def tales := FabCards.LSS.LSS_005_B

private def heroCard (name : String) : CardDef :=
  { id := ⟨name⟩
    front := { name := "Fixture Hero", types := [.hero], life := some 20, intellect := some 4 } }

private def act (player : PlayerId) (kind : ActionKind) : Action := ⟨.player player, kind⟩

private def board : GameState :=
  let s : GameState := {
    config := .ccDuel, cards := ⟨[tales]⟩, active := some payer, turn := 4,
    phase := .actionPhase, turnOrder := [payer, opponent], pending := [.priority payer 0] }
  ((s.setLife payer 20).setLife opponent 20).setPool payer { actionPoints := 2, resources := 10 }

private def tokenIn (s : GameState) (player : PlayerId) (id : CardId) : Bool :=
  (s.zone (.player player .permanent)).any fun obj =>
    (s.obj? obj).any fun object => object.kind.cardId? == some id

/-- Play Tales of Adventure and let the other hero choose one of the ten tokens. -/
private def scenario : Option Bool := do
  let (s, _) ← placeCard board payer .hero (heroCard "tales-payer-hero")
  let (s, _) ← placeCard s opponent .hero (heroCard "tales-opponent-hero")
  let (s, card) ← placeInHand s payer tales
  let announced ← runActions s [act payer (.playCard card)]
  let ready ← runActions announced passBoth
  let (chosen, _) ← (step 64 ready (act opponent (.pickMode 0))).toOption
  let (done, _) ← (advance 64 chosen []).toOption
  return tokenIn done opponent FabCards.UPR.UPR_042.id &&
    tokenIn done payer FabCards.CRU.CRU_197.id &&
    tokenIn done payer FabCards.EVR.EVR_195.id &&
    tokenIn done payer FabCards.DYN.DYN_243.id

#guard scenario == some true

end FabTest.TalesOfAdventureSimulations

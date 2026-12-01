module

import FabCards.HVY
import FabCards.RVD
import FabCards.TCC
import FabTest.CruSimulationFixtures
meta import FabCards.HVY
meta import FabCards.RVD
meta import FabCards.TCC
meta import FabTest.CruSimulationFixtures

namespace FabTest.RevealedDeckRoutingSimulations

open Fab FabCards FabTest.CruSimulationFixtures

private def attack : CardDef :=
  { id := ⟨"deck-routing-attack"⟩
    front := { name := "Fixture attack", types := [.action], subtypes := [.attack], power := some 2 } }

private def strong : CardDef :=
  { attack with id := ⟨"deck-routing-strong"⟩, front := { attack.front with power := some 6 } }

private def evo : CardDef :=
  { id := ⟨"deck-routing-evo"⟩
    front := { name := "Fixture Evo", types := [.equipment], subtypes := [.evo] } }

private def board (cards : List CardDef) : GameState :=
  let s : GameState := {
    config := GameConfig.ccDuel, cards := ⟨[attack, strong, evo] ++ cards⟩,
    active := some payer, turnOrder := [payer, opponent], phase := .actionPhase,
    pending := [.priority payer 0] }
  (((s.setLife payer 20).setLife opponent 20).setPool payer { actionPoints := 1 })

private def revealRoute (card : CardDef) (top : CardDef) (keep : Bool)
    (armor : Bool := false) : Option Bool := do
  let deck := Zone.player opponent .deck
  let (s, tail) ← placeCard (board [card]) opponent .deck attack
  let (s, first) ← placeCard s opponent .deck top
  let (s, source) ← placeCard s opponent (if armor then .head else .hand) card
  let (s, attacking) ← placeInHand s payer attack
  let defense ← runActions s (⟨.player payer, .playCard attacking⟩ :: (passBoth ++ passBoth))
  let declared ← runActions defense [⟨.player opponent, .defendCard source⟩,
    ⟨.player opponent, .defendDone⟩]
  let queued ← if armor then runActions declared (passBoth ++ passBoth ++ passBoth ++ passBoth)
    else some declared
  let [trigger] := queued.pendingTriggers | none
  let resolved ← runActions queued ([⟨.player payer, .pickTriggerStart opponent⟩,
    ⟨.player opponent, .pickTrigger trigger.id⟩] ++ passBoth)
  return resolved.zone deck == (if keep then [first, tail] else [tail, first]) &&
    (!armor || (resolved.zone (.player opponent .head)).isEmpty)

#guard [TCC.TCC_019_R, TCC.TCC_022_Y, TCC.TCC_026_B].all fun card =>
  revealRoute card evo true == some true && revealRoute card strong false == some true

#guard [HVY.HVY_020_R, RVD.RVD_015_Y, HVY.HVY_022_B].all fun card =>
  revealRoute card strong true == some true && revealRoute card attack false == some true

#guard revealRoute RVD.RVD_003 strong true true == some true
#guard revealRoute RVD.RVD_003 attack false true == some true

end FabTest.RevealedDeckRoutingSimulations

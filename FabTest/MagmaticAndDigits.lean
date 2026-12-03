module

import FabCards.PEN
import FabCards.SEA
import FabTest.CruSimulationFixtures
meta import FabCards.PEN
meta import FabCards.SEA
meta import FabTest.CruSimulationFixtures

namespace FabTest.MagmaticAndDigits

open Fab FabCards FabTest.CruSimulationFixtures

private def aura : CardDef := {
  id := ⟨"Carapace Aura fixture"⟩
  front := {
    name := "Carapace Aura fixture", types := [.action], subtypes := [.aura]
    cost := some { actionPoints := 1 } } }

private def board (resources : Nat) : GameState :=
  let s : GameState := {
    config := .ccDuel, cards := ⟨[PEN.PEN_017, PEN.PEN_060, aura, SEA.SEA_042, WTR.WTR_075]⟩
    active := some payer, turn := 4, turnOrder := [payer, opponent]
    phase := .actionPhase, pending := [.priority payer 0] }
  ((s.setLife payer 30).setLife opponent 30).setPool payer { actionPoints := 2, resources }

private def act (kind : ActionKind) : Action := ⟨.player payer, kind⟩

private def magmatic (startsTapped accept : Bool) (resources : Nat) : Option Bool := do
  let (s, gear) ← placeCard (board resources) payer .chest PEN.PEN_017
  let (s, card) ← placeInHand s payer aura
  let s := updateSingleObject s gear (fun object => { object with tapped := startsTapped })
  let announced ← runActions s [act (.playCard card)]
  let paid ← resolveSingleTrigger announced
  let mayPay := !startsTapped && resources > 0
  let choices := legalActions paid
  let final ← if startsTapped then some paid else runActions paid [act (.pickMay accept)]
  let spent := mayPay && accept
  let surge := final.visibleControlledPermanentCount payer { types := [.token], nameIn := ["Seismic Surge"] }
  return PEN.PEN_017.wfBool && choices.contains (act (.pickMay true)) == mayPay &&
    (final.obj? gear).any (·.tapped == (startsTapped || spent)) &&
    (final.poolOf payer).resources == resources - (if spent then 1 else 0) &&
    surge == (if spent then 1 else 0)

#guard magmatic false true 2 == some true
#guard magmatic false false 2 == some true
#guard magmatic true false 2 == some true
#guard magmatic false false 0 == some true

private def cog (s : GameState) (player : PlayerId) (tapped : Bool) : Option (GameState × ObjId) :=
  addObject s (.player player .permanent) {
    kind := .token SEA.SEA_042.id, owner := player, controller := player
    timestamp := ⟨0⟩, tapped } .top

private def digits : Option Bool := do
  let (s, gear) ← placeCard (board 0) payer .arms PEN.PEN_060
  let (s, cost) ← cog s payer false
  let (s, spare) ← cog s payer false
  let (s, exhausted) ← cog s payer true
  let (s, foreign) ← cog s opponent false
  let activation (id : ObjId) := act (.activateAbility gear 0 (some id))
  let options := legalActions s
  let paid ← runActions s [activation cost]
  let settled ← runActions paid passBoth
  return PEN.PEN_060.wfBool && (options.contains (activation cost)) && (options.contains (activation spare)) &&
    !(options.contains (activation exhausted)) && !(options.contains (activation foreign)) &&
    (paid.obj? gear).any (·.tapped) && (paid.obj? cost).any (·.tapped) &&
    !(paid.obj? spare).any (·.tapped) &&
    (settled.characteristics gear).bind (·.defense) == some 2 &&
    (settled.finishTurnEffects.characteristics gear).bind (·.defense) == some 1

#guard digits == some true

end FabTest.MagmaticAndDigits

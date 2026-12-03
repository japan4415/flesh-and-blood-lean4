module

import FabCards.OMN
import FabTest.CruSimulationFixtures
meta import FabCards.OMN
meta import FabTest.CruSimulationFixtures

namespace FabTest.OmensOfArcana

open Fab FabCards FabTest.CruSimulationFixtures

private def hero : CardDef :=
  { id := ⟨"Omens macro test hero"⟩
    front := { name := "Omens macro test hero", types := [.hero], life := some 20, intellect := some 2 } }

private def ordinary : CardDef :=
  { id := ⟨"Omens macro test action"⟩
    front := { name := "Omens macro test action", types := [.action], pitch := some 3 } }

private def initial (format : Format) (set : String) : Option GameState := do
  let s : GameState := {
    config := { format, limitedSet := some ⟨set⟩ }, phase := .setup, active := some payer,
    turnOrder := [payer, opponent], cards := ⟨[hero, ordinary, OMN.OMN_203, OMN.OMN_227]⟩
    pending := [.openingDraws, .beginTurn] }
  let s := (s.setLife payer 20).setLife opponent 20
  [payer, opponent].foldlM (fun current player => do
    let (current, _) ← placeCard current player .hero hero
    let (current, _) ← placeCard current player .deck ordinary
    let (current, _) ← placeCard current player .deck ordinary
    return current) s

private def clearSetup (format : Format) (set : String) (enabled : Bool) : Option Bool := do
  let start ← initial format set
  let (ready, events) ← (advance 64 start []).toOption
  let spawned := events.filterMap fun
    | .tokenCreated player _ token => if token == OMN.OMN_203.id then some player else none
    | _ => none
  let count := if enabled then 1 else 0
  return OMN.OMN_227.wfBool && !(knownCardNames ready).contains "Omens of Arcana" &&
    start.config.usesOmensOfArcana == enabled && spawned == (if enabled then [payer, opponent] else []) &&
    ready.phase == .actionPhase && ready.turn == 1 && [payer, opponent].all fun player =>
      (ready.zone (.player player .hand)).length == 2 &&
      controlledPermanentCount ready player OMN.OMN_203.id == count &&
      (spellvoidEffects ready player).length == count

#guard [(.sealed, "OMN", true), (.draft, "OMN", true), (.sealed, "PEN", false), (.blitz, "OMN", false)]
  |>.all fun (format, set, enabled) => clearSetup format set enabled == some true

private def laterTokens : Option Bool := do
  let start ← initial .sealed "OMN"
  let (ready, _) ← (advance 64 start []).toOption
  let first ← (ready.zone (.player payer .permanent)).head?
  let withLater := createTokens ready payer OMN.OMN_203.id 1
  let later ← (withLater.zone (.player payer .permanent)).head?
  let effect ← (spellvoidEffects withLater payer).find? (·.source == later)
  let attack := Frame.run opponent ⟨0⟩ false [] [.prim (.dealDamage .arcane (.seated payer) (.const 2))]
  let combat := { withLater with pending := attack :: withLater.pending }
  let (offered, _) ← (advance 64 combat []).toOption
  let done ← runActions offered [⟨.player payer, .pickReplacement (some effect.id)⟩, ⟨.player payer, .pickReplacement none⟩]
  return later != first && effect.action == .spellvoidPrevent 1 && (done.locate later).isNone &&
    done.lifeOf payer == 19 && (done.locate first).isSome &&
    (spellvoidEffects done payer).length == 1 && (spellvoidEffects done opponent).length == 1

#guard laterTokens == some true

end FabTest.OmensOfArcana

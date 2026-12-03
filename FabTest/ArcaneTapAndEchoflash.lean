module

import FabCards.OMN
import FabTest.CruSimulationFixtures
meta import FabCards.OMN
meta import FabTest.CruSimulationFixtures

namespace FabTest.ArcaneTapAndEchoflash

open Fab FabCards FabTest.CruSimulationFixtures

private def hero : CardDef :=
  { id := ⟨"Wizard spell test hero"⟩
    front := { name := "Wizard spell test hero", types := [.hero], life := some 40, intellect := some 4 } }

private def reply : CardDef :=
  { id := ⟨"Wizard spell test instant"⟩
    front := { name := "Wizard spell test instant", types := [.instant], cost := some {} } }

private def action : CardDef :=
  { id := ⟨"Wizard spell test action"⟩
    front := { name := "Wizard spell test action", types := [.action], cost := some { actionPoints := 1 } } }

private def ally : CardDef :=
  { id := ⟨"Wizard spell test ally"⟩
    front := { name := "Wizard spell test ally", types := [.action], subtypes := [.ally], life := some 12 } }

private def board (cards : List CardDef) : Option (GameState × ObjId × ObjId) := do
  let s : GameState := {
    config := .ccDuel, turnOrder := [payer, opponent], active := some payer, turn := 4
    phase := .actionPhase, pending := [.priority payer 0], cards := ⟨hero :: reply :: action :: ally :: cards⟩ }
  let s := ((s.setLife payer 40).setLife opponent 40).setPool payer { resources := 10, actionPoints := 3 }
  let (s, ourHero) ← placeCard s payer .hero hero
  let (s, theirHero) ← placeCard s opponent .hero hero
  return (s, ourHero, theirHero)

private def act (kind : ActionKind) : Action := ⟨.player payer, kind⟩

private def cast (s : GameState) (card : CardDef) (target : ObjId) : Option GameState := do
  let (s, id) ← placeInHand s payer card
  runActions s ([act (.playCard id), act (.pickObjectTarget target)] ++ passBoth)

private def lessons (card : CardDef) (damage : Int) (withInstant tap : Bool) : Option Bool := do
  let (s, ourHero, theirHero) ← board [card]
  let (s, top) ← placeCard s payer .deck action
  let (s, wrong) ← placeCard s payer .graveyard action
  let (s, instant) ← if withInstant then placeCard s payer .graveyard reply else some (s, wrong)
  let offered ← cast s card theirHero
  let afterTap ← runActions offered [act (.pickMode (if tap then 1 else 0))]
  let pick := act (.pickShuffleCard (some instant))
  let skip := act (.pickShuffleCard none)
  let finished ← if tap && withInstant then runActions afterTap [pick, skip] else some afterTap
  let bottomsInstant := tap && withInstant
  let deck := finished.zone (.player payer .deck)
  return card.wfBool && 40 - finished.lifeOf opponent == damage &&
    (finished.obj? ourHero).any (·.tapped == tap) && deck.head? == some top &&
    (finished.zone (.player payer .graveyard)).contains wrong &&
    ((finished.locate instant).isNone == bottomsInstant) &&
    (deck.getLast?.any fun id => (finished.cardDefOf? id).any (·.id == reply.id)) == bottomsInstant

#guard [(OMN.OMN_124_R, 4), (OMN.OMN_125_Y, 3), (OMN.OMN_126_B, 2)].all fun (card, damage) =>
  [false, true].all fun withInstant => [false, true].all fun tap => lessons card damage withInstant tap == some true

private def payoff (card : CardDef) (damage : Int) (redPonder tap : Bool) : Option Bool := do
  let (s, ourHero, _) ← board [card, DYN.DYN_244]
  let (s, creature) ← placeCard s opponent .permanent ally
  let offered ← cast s card creature
  let settled ← runActions offered [act (.pickMode (if tap then 1 else 0))]
  let held := controlledPermanentCount settled payer DYN.DYN_244.id
  return card.wfBool && (settled.obj? ourHero).any (·.tapped == tap) &&
    (livingPermanent? settled creature).map Prod.snd == some (12 - damage) &&
    held == (if redPonder && tap then 1 else 0) &&
    (settled.poolOf payer).actionPoints == (if !redPonder && tap then 3 else 2)

#guard [true, false].all fun tap =>
  payoff OMN.OMN_134_R 4 false tap == some true &&
  payoff OMN.OMN_136_R 5 true tap == some true

private def fullyPrevented : Option Bool := do
  let card := OMN.OMN_136_R
  let (s, ourHero, theirHero) ← board [card, DYN.DYN_244]
  let shield := Effect.prim (.preventNextDamage (.seated opponent) (.const 5) .thisTurn (some .arcane))
  let (ready, _) ← (advance 64 { s with pending := .run opponent theirHero false [] [shield] :: s.pending } []).toOption
  let settled ← cast ready card theirHero
  return settled.lifeOf opponent == 40 && (settled.obj? ourHero).any (!·.tapped) &&
    !(legalActions settled).contains (act (.pickMode 1)) && controlledPermanentCount settled payer DYN.DYN_244.id == 0

#guard fullyPrevented == some true

private def echoflash : Option Bool := do
  let card := OMN.OMN_099_Y
  let (s, ourHero, _) ← board [card]
  let (s, id) ← placeInHand s payer card
  let played ← runActions s [act (.playCard id), act (.pickHeroTarget opponent)]
  let [layer] := played.zone .stack | none
  let spelling ← runActions played passBoth
  let [trigger] := spelling.pendingTriggers | none
  let stacked ← runActions spelling [act (.pickTriggerStart payer), act (.pickTrigger trigger.id (some opponent))]
  let resolved ← runActions stacked passBoth
  return card.wfBool && spelling.lifeOf opponent == 39 && resolved.lifeOf opponent == 38 &&
    spelling.arcaneDamageFrom layer == 1 && spelling.arcaneDamageFrom ourHero == 0 &&
    resolved.arcaneDamageFrom layer == 1 && resolved.arcaneDamageFrom ourHero == 1 &&
    (resolved.zone (.player payer .graveyard)).length == 1

#guard echoflash == some true

end FabTest.ArcaneTapAndEchoflash

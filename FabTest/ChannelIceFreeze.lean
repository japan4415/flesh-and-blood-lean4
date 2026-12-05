module

import FabCards.PEN
import FabTest.CruSimulationFixtures
meta import FabCards.PEN
meta import FabTest.CruSimulationFixtures

namespace FabTest.ChannelIceFreeze

open Fab FabCards FabTest.CruSimulationFixtures

private def hero : CardDef := {
  id := ⟨"Channel Ice hero fixture"⟩
  front := { name := "Channel Ice hero", types := [.hero], life := some 40 } }

private def instant : CardDef := {
  id := ⟨"Channel Ice instant fixture"⟩
  front := { name := "Channel Ice instant", types := [.instant], cost := some {} } }

private def aura : CardDef := {
  id := ⟨"Channel Ice aura fixture"⟩
  front := { name := "Channel Ice aura", types := [.action], subtypes := [.aura] } }

private def board (card : CardDef) : GameState :=
  let s : GameState := {
    config := .ccDuel, cards := ⟨[card, hero, instant, aura, ELE.ELE_111]⟩, active := some payer
    turn := 4, phase := .actionPhase, turnOrder := [payer, opponent], pending := [.priority payer 0] }
  ((s.setLife payer 40).setLife opponent 40).setPool payer { actionPoints := 1 }

private def act (action : ActionKind) : Action := ⟨.player payer, action⟩

private def glaze : Option Bool := do
  let card := PEN.PEN_229_B
  let (s, theirHero) ← placeCard (board card) opponent .hero hero
  let (s, theirSpell) ← placeCard s opponent .arsenal instant
  let (s, ownSpell) ← placeCard s payer .arsenal instant
  let (s, installed) ← placeCard s payer .permanent card
  let withFrostbite := createTokens s opponent ELE.ELE_111.id 1 0 .chest [] (some payer)
  let frozenHero := freezeObjects s payer installed [theirHero]
  let broken := (execPrim withFrostbite payer installed [] (.destroy .self_)).1
  return card.wfBool && canPlayCard s opponent theirSpell &&
    (withFrostbite.frozenArsenalCards opponent).contains theirSpell &&
    !(canPlayCard withFrostbite opponent theirSpell) && canPlayCard withFrostbite payer ownSpell &&
    !(canPlayCard frozenHero opponent theirSpell) && canPlayCard broken opponent theirSpell

#guard glaze == some true

private def cradle (targetLeaves : Bool) : Option Bool := do
  let card := PEN.PEN_230_B
  let (s, casting) ← placeInHand (board card) payer card
  let (s, nonPermanent) ← placeCard s opponent .hero hero
  let (s, target) ← placeCard s opponent .permanent aura
  let s := freezeObjects s payer target [target]
  let entered ← runActions s (act (.playCard casting) :: passBoth)
  let declared ← runActions entered [act (.pickTriggerStart payer)]
  let [trigger] := declared.pendingTriggers | none
  let select (id : ObjId) := act (.pickTrigger trigger.id none (some id))
  let stacked ← runActions declared [select target]
  let responding := if targetLeaves then (execPrim stacked opponent target [] (.destroy .self_)).1 else stacked
  let resolved ← runActions responding passBoth
  let next := ({ resolved with turn := resolved.turn + 1 }).startTurnEffects
  let installed ← (next.zone (.player payer .permanent)).find? fun id =>
    (next.cardDefOf? id).any (·.id == card.id)
  let gone := (execPrim next payer installed [] (.destroy .self_)).1
  return card.wfBool && (legalActions declared).contains (select target) &&
    !(legalActions declared).contains (select nonPermanent) &&
    next.isFrozen target == !targetLeaves && !gone.isFrozen target &&
    next.activeEffects.any (fun effect => effect.op == .freeze && effect.duration == .whileSourceInArena) ==
      !targetLeaves

#guard cradle false == some true
#guard cradle true == some true

end FabTest.ChannelIceFreeze

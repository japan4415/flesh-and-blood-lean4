module

import FabCards.UPR
import FabTest.CruSimulationFixtures
meta import FabCards.UPR
meta import FabTest.CruSimulationFixtures

namespace FabTest.DragonRevealCounts

open Fab FabCards FabTest.CruSimulationFixtures

private def dracona := UPR.UPR_006_R
private def tomeltai := UPR.UPR_007_R
private def searing := UPR.UPR_099_R
private def ash := UPR.UPR_043
private def sandikai := UPR.UPR_003

private def spell (color : ColorStrip) : CardDef :=
  { id := ⟨"fixture-dragon-reveal-count-" ++ reprStr color⟩
    front := { name := "Fixture reveal", color := some color, types := [.action] } }

private def ally : CardDef :=
  { id := ⟨"fixture-dragon-reveal-count-ally"⟩
    front := { name := "Fixture ally", subtypes := [.ally], life := some 6, power := some 1 } }

private def equipment (defense : Option Int) : CardDef :=
  { id := ⟨"fixture-dragon-reveal-equipment-" ++ reprStr defense⟩
    front := { name := "Fixture equipment", types := [.equipment], defense } }

private def initial : GameState :=
  let s : GameState := {
    config := .ccDuel, cards := ⟨[
      dracona, tomeltai, searing, ash, sandikai, ally, spell .red, spell .blue, equipment (some 1), equipment none]⟩
    active := some payer, turnOrder := [payer, opponent], turn := 6, phase := .actionPhase
    pending := [.priority payer 0] }
  ((s.setLife payer 40).setLife opponent 40).setPool payer { resources := 10, actionPoints := 6 }

private def act (kind : ActionKind) : Action := ⟨.player payer, kind⟩
private def other (kind : ActionKind) : Action := ⟨.player opponent, kind⟩

private def attackHero (s : GameState) (announcement : ActionKind) : Option GameState := do
  let announced ← runActions s [act announcement]
  let choice := act (.pickHeroTarget opponent)
  let paid ← if (legalActions announced).contains choice then runActions announced [choice] else some announced
  runActions paid passBoth

private def attack (s : GameState) (invocation : CardDef) : Option GameState := do
  let (equipped, _) ← placeCard s payer .weapon sandikai
  let ready := createTokens equipped payer ash.id 1
  let [material] := ready.zone (.player payer .permanent) | none
  let (held, card) ← placeInHand ready payer invocation
  let summoned ← runActions held ([act (.playCard card), act (.pickObjectTarget material)] ++ passBoth)
  let [dragon] := summoned.zone (.player payer .permanent) | none
  attackHero summoned (.activateAbility dragon 1)

private def reveal (s : GameState) : Option (GameState × List Event) := do
  let [trigger] := s.pendingTriggers | none
  let deciding ← runActions s [act (.pickTriggerStart payer), act (.pickTrigger trigger.id), act .pass]
  (step 64 deciding (other .pass)).toOption

private def revealedIds (events : List Event) : List ObjId :=
  events.filterMap fun
    | .revealed owner card _ => if owner == payer then some card else none
    | _ => none

private def flare (selectAlly : Bool) : Option Bool := do
  let (s, _) ← placeCard initial payer .deck (spell .red)
  let (s, _) ← placeCard s payer .deck (spell .red)
  let deck := s.zone (.player payer .deck)
  let (s, target) ← placeCard s opponent .permanent ally
  let attacking ← attack s dracona
  let (choosing, events) ← reveal attacking
  let resolved ← runActions choosing [act (.pickMode (if selectAlly then 1 else 0))]
  return dracona.front.wfBool && dracona.back.any (·.wfBool) &&
    revealedIds events == deck && resolved.zone (.player payer .deck) == deck &&
    resolved.lifeOf opponent == (if selectAlly then 40 else 36) &&
    (livingPermanent? resolved target).any (fun (_, life) => life == if selectAlly then 2 else 6)

#guard [false, true].all fun targetAlly => flare targetAlly == some true

private def scorch (red : Bool) (defense : Option Int) : Option Bool := do
  let (s, top) ← placeCard initial payer .deck (spell (if red then .red else .blue))
  let (s, target) ← placeCard s opponent .head (equipment defense)
  let attacking ← attack s tomeltai
  let (resolved, events) ← reveal attacking
  let destroyed := red && defense.isSome
  return tomeltai.front.wfBool && tomeltai.back.any (·.wfBool) &&
    revealedIds events == [top] && resolved.zone (.player payer .deck) == [top] &&
    (resolved.locate target == none) == destroyed &&
    if destroyed then
      (resolved.zone (.player opponent .graveyard)).any (fun id => (resolved.cardDefOf? id).any
        (·.id == (equipment defense).id))
    else (resolved.obj? target).any (fun obj => obj.counterCount .minusOneDefense == if red then 1 else 0)

#guard scorch true (some 1) == some true
#guard scorch true none == some true
#guard scorch false (some 1) == some true

private def rupture (oldLinks : Nat) : Option Bool := do
  let (s, target) ← placeCard initial opponent .permanent ally
  let (s, held) ← placeInHand s payer searing
  let links : List ChainLink := (List.range oldLinks).map fun index =>
    { linkId := ⟨index + 1⟩, attacker := payer, defender := opponent
      attackLki := { cardId := none, name := "Fixture earlier link", owner := payer, controller := payer } }
  let ready := { s with combat := some { step := .resolution, links } }
  let attacking ← attackHero ready (.playCard held)
  let result ← if oldLinks < 3 then some attacking else do
    let [trigger] := attacking.pendingTriggers | none
    runActions attacking ([act (.pickTriggerStart payer), act (.pickTrigger trigger.id none (some target))] ++ passBoth)
  return searing.front.wfBool && attacking.pendingTriggers.length == (if oldLinks < 3 then 0 else 1) &&
    (livingPermanent? result target).any (fun (_, life) => life == if oldLinks < 3 then 6 else 4)

#guard rupture 2 == some true
#guard rupture 3 == some true

private def redHotTarget (links : Nat) (targetAlly : Bool) (colors : List ColorStrip) : Option Bool := do
  let redHot := UPR.UPR_090_R
  let hero : CardDef := {
    id := ⟨"Red Hot fixture hero"⟩, front := { name := "Fixture Hero", types := [.hero], life := some 40 } }
  let initial := { initial with cards := ⟨[redHot, hero, ally, spell .red, spell .blue]⟩ }
  let (s, heroId) ← placeCard initial opponent .hero hero
  let (s, allyId) ← placeCard s opponent .permanent ally
  let (s, strike) ← placeInHand s payer redHot
  let (board, deck) ← colors.reverse.foldlM (fun (state, inserted) color => do
    let (after, id) ← placeCard state payer .deck (spell color)
    return (after, id :: inserted)) (s, [])
  let linksBefore : List ChainLink := (List.range links).map fun index =>
    { linkId := ⟨index + 30⟩, attacker := payer, defender := opponent
      attackLki := {
        cardId := none, name := "Fixture earlier link", owner := payer, controller := payer,
        supertypes := if index == 0 then [.talent .draconic] else [] } }
  let ready := { board with combat := some { step := .resolution, links := linksBefore } }
  let attacking ← attackHero ready (.playCard strike)
  if links < 3 then
    return attacking.pendingTriggers.isEmpty && attacking.zone (.player payer .deck) == deck
  let [trigger] := attacking.pendingTriggers | none
  let target := if targetAlly then allyId else heroId
  let declared ← runActions attacking
    [act (.pickTriggerStart payer), act (.pickTrigger trigger.id none (some target)), act .pass]
  let (damaged, events) ← (step 64 declared (other .pass)).toOption
  let destination := Zone.player payer .deck
  let .chanceShuffle shuffle :: _ := damaged.pending | none
  let (shuffled, _) ← (step 64 damaged ⟨.chance, .shuffleOrder deck.reverse⟩).toOption
  let amount := (colors.take 2).count .red
  let inflicted := if targetAlly then Event.damageDealtToLivingCard allyId .generic amount
    else .damageDealt opponent .generic amount
  return redHot.wfBool && shuffle == destination && revealedIds events == deck.take 2 &&
    (amount == 0 || events.contains inflicted) && shuffled.zone destination == deck.reverse &&
    damaged.lifeOf opponent == (if targetAlly then 40 else 40 - Int.ofNat amount) &&
    (livingPermanent? damaged allyId).any (fun (_, life) => life == if targetAlly then 6 - Int.ofNat amount else 6)

#guard redHotTarget 2 false [.red] == some true
#guard redHotTarget 3 false [.red, .blue, .red] == some true
#guard redHotTarget 3 true [.red] == some true
#guard redHotTarget 3 true [.blue] == some true

end FabTest.DragonRevealCounts

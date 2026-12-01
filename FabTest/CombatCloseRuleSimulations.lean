module

import FabCards.ELE
import FabCards.SUP
import FabTest.CruSimulationFixtures
meta import FabCards.ELE
meta import FabCards.SUP
meta import FabTest.CruSimulationFixtures

namespace FabTest.CombatCloseRuleSimulations

open Fab FabTest.CruSimulationFixtures
open FabCards

private def forest := ELE.ELE_119_R
private def boasts := SUP.SUP_052_R
private def toughness := SUP.SUP_241

private def shield : CardDef :=
  { id := ⟨"close-test-block"⟩
    front := { name := "Close fixture block", types := [.block], defense := some 10 } }

private def marker : CardDef :=
  { id := ⟨"close-test-marker"⟩
    front := { name := "Close fixture marker", types := [.instant], cost := some {} } }

private def board : GameState :=
  let s : GameState :=
    { config := .ccDuel, cards := ⟨[forest, boasts, toughness, shield, marker]⟩,
      turn := 5, active := some payer, turnOrder := [payer, opponent], phase := .actionPhase,
      pending := [.priority payer 0] }
  ((s.setLife payer 30).setLife opponent 30).setPool payer { resources := 20, actionPoints := 3 }

private def cardIn (s : GameState) (player : PlayerId) (zone : ZoneKind) (card : CardDef) : Bool :=
  (s.zone (.player player zone)).any fun id => (s.obj? id).any (·.kind.cardId? == some card.id)

private def attackSequence (s : GameState) (attack : ObjId)
    (block : Option ObjId) : Option GameState := do
  let defended ← runActions s ([⟨.player payer, .playCard attack⟩] ++ passBoth ++ passBoth)
  let actions := block.toList.map (fun id => Action.mk (.player opponent) (.defendCard id))
  runActions defended (actions ++ [⟨.player opponent, .defendDone⟩] ++ passBoth ++ passBoth ++ passBoth ++ passBoth)

private def finishCloseTrigger (s : GameState) (player : PlayerId) : Option GameState := do
  let trig ← s.pendingTriggers.find? (·.controller == player)
  let start := match s.pending.head? with
    | some (.chooseTriggerStart who) => [Action.mk (.player who) (.pickTriggerStart who)]
    | _ => []
  runActions s (start ++ [⟨.player player, .pickTrigger trig.id none none⟩])

private def evergreenScenario (fromArsenal : Bool) : Option Bool := do
  let (decked, top) ← placeCard board payer .deck marker
  let (s, source) ← placeCard decked payer (if fromArsenal then .arsenal else .hand) forest
  let closing ← attackSequence s source none
  let link ← closing.combat.bind CombatChain.activeLink?
  let id ← link.attack
  let after ← finishCloseTrigger closing payer
  let atBottom := ((after.zone (.player payer .deck)).getLast?).any fun id =>
    (after.obj? id).any (·.kind.cardId? == some forest.id)
  return closing.combat.any (·.step == .close) && link.hit && closing.locate id == some .combatChain &&
    after.combat.isNone && (after.zone (.player payer .deck)).head? == some top &&
    atBottom == fromArsenal && cardIn after payer .graveyard forest == !fromArsenal

#guard evergreenScenario false == some true
#guard evergreenScenario true == some true

private def missedScenario (hit defended : Bool) : Option Bool := do
  let played := if defended then forest else boasts
  let (s, attack) ← placeInHand board payer played
  let (s, blocker) ← placeInHand s opponent (if defended then boasts else shield)
  let closing ← attackSequence s attack (if hit then none else some blocker)
  let link ← closing.combat.bind CombatChain.activeLink?
  let after ← if defended then do
    let after ← finishCloseTrigger closing payer
    finishCloseTrigger after opponent
  else finishCloseTrigger closing payer
  let hasToughness := cardIn after opponent .permanent toughness
  return closing.combat.any (·.step == .close) && after.combat.isNone &&
    (if defended then link.defending.length == 1 else link.hit == hit) &&
    hasToughness == (!hit && !defended)

#guard missedScenario true false == some true
#guard missedScenario false false == some true
#guard missedScenario false true == some true

private def placeArena (s : GameState) (zone : Zone) (card : CardDef) : Option (GameState × ObjId) :=
  addObject s zone {
    kind := .card ⟨s.nextId⟩ card.id, owner := payer, controller := payer, timestamp := ⟨0⟩ } .top

private def closingWithLayers : Option Bool := do
  let (s, attack) ← placeArena board .stack boasts
  let (s, action) ← placeArena s .stack marker
  let (s, source) ← placeArena s .combatChain forest
  let link : ChainLink := {
    linkId := ⟨1⟩, attack := some source, attacker := payer, defender := opponent,
    playedFromArsenal := true,
    attackLki := captureLki s source payer }
  let grant : LayerInfo := { controller := payer, triggerEffect := some (.prim (.gainLife .controller (.const 1))) }
  let closing : GameState := {
    s with combat := some { step := .resolution, links := [link] }
           layerMeta := s.layerMeta.insert action.n grant, pending := [.combatStep .close source] }
  let (choosing, events) ← (advance 64 closing []).toOption
  let after ← finishCloseTrigger choosing payer
  return (choosing.zone .stack).contains action && !(choosing.zone .stack).contains attack &&
    events.any (fun
      | .moved original _ .stack (.player player .graveyard) => original == attack && player == payer
      | _ => false) &&
    choosing.lifeOf payer == 30 && after.lifeOf payer == 31 && after.combat.isNone &&
    cardIn after payer .deck forest && (after.zone .stack).isEmpty

#guard closingWithLayers == some true

end FabTest.CombatCloseRuleSimulations

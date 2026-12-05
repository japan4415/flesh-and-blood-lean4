module

import FabCards.HVY
import FabCards.EVO
import FabTest.CruSimulationFixtures
meta import FabCards.HVY
meta import FabCards.EVO
meta import FabTest.CruSimulationFixtures

namespace FabTest.EvoMagneto

open Fab FabCards FabTest.CruSimulationFixtures

private def attack : CardDef :=
  { id := ⟨"Magneto test attack"⟩, front :=
    { name := "Fixture Attack", types := [.action], subtypes := [.attack],
      cost := some { actionPoints := 1 }, power := some 3, defense := some 3 } }

private def item (cost : Nat) : CardDef :=
  { id := ⟨"Magneto item " ++ toString cost⟩, front :=
    { name := "Fixture Item", types := [.action], subtypes := [.item], cost := some { resources := cost } } }

private def act (p : PlayerId) (kind : ActionKind) : Action := ⟨.player p, kind⟩

private def equipped : Option (GameState × ObjId × ObjId) := do
  let s : GameState := {
    config := .ccDuel, cards := ⟨[HVY.HVY_248_B, EVO.EVO_020, attack, item 0, item 1, item 2]⟩
    active := some opponent, phase := .actionPhase, turn := 4, turnOrder := [payer, opponent]
    pending := [.priority opponent 0] }
  let s := ((s.setLife payer 20).setLife opponent 20).setPool opponent { actionPoints := 1, resources := 1 }
  let (s, base) ← placeCard s opponent .arms EVO.EVO_020
  let (s, evo) ← placeInHand s opponent HVY.HVY_248_B
  let equipped ← runActions s (act opponent (.playCard evo) :: passBoth.reverse)
  let [host] := equipped.zone (.player opponent .arms) | none
  let [.physical material] := evoSubcards equipped host | none
  if (equipped.cardDefOf? host).map (·.id) != some HVY.HVY_248_B.id ||
      (equipped.cardDefOf? material).map (·.id) != (s.cardDefOf? base).map (·.id) then none
  else
    let ready := { equipped with active := some payer, pending := [.priority payer 0] }
    some (ready.setPool payer { actionPoints := 1 }, host, material)

private def enterDefense (s : GameState) (host : ObjId) (ally : Bool := false) : Option GameState := do
  let (s, attacking) ← placeInHand s payer attack
  let entered ← runActions s ([act payer (.playCard attacking)] ++ passBoth ++ passBoth)
  let entered := if ally then
    { entered with combat := entered.combat.map fun chain =>
        chain.updateActiveLink fun link =>
          { link with attackLki := { link.attackLki with subtypes := .ally :: link.attackLki.subtypes } } }
    else entered
  runActions entered [act opponent (.defendCard host), act opponent .defendDone]

private def chooseMaterial (s : GameState) (material : ObjId) : Option GameState := do
  let .chooseModal _ _ _ _ options _ :: _ := s.pending | none
  let choice ← options.findIdx? fun
    | .prim (.equipmentOperation (.destroyEvoMaterial _ (some (.physical id)))) => id == material
    | _ => false
  runActions s [act opponent (.pickMode choice)]

private def targetAndResolve (cost : Nat) (accept removeTarget : Bool) : Option Bool := do
  let (s, host, material) ← equipped
  let (s, target) ← placeCard s payer .permanent (item cost)
  let (s, other) ← placeCard s payer .permanent (item (1 - cost))
  let (s, costly) ← placeCard s payer .permanent (item 2)
  let (s, own) ← placeCard s opponent .permanent (item 1)
  let defended ← enterDefense s host
  let [trigger] := defended.pendingTriggers | none
  let choosing ← runActions defended [act payer (.pickTriggerStart opponent)]
  let pick id := act opponent (.pickTrigger trigger.id none (some id))
  let (stacked, events) ← (step 64 choosing (pick target)).toOption
  let [layer] := stacked.zone .stack | none
  let awaiting ← if removeTarget then
      (moveObj stacked target (.player payer .graveyard)).map Prod.fst
    else some stacked
  let offer ← runActions awaiting passBoth
  let result ← if removeTarget then some offer else if accept then chooseMaterial offer material
    else runActions offer [act opponent (.pickMode 0)]
  let gained := accept && !removeTarget
  return (legalFrameActions choosing).contains (pick target) &&
    (legalFrameActions choosing).contains (pick other) &&
    !(legalFrameActions choosing).contains (pick costly) &&
    !(legalFrameActions choosing).contains (pick own) &&
    events.contains (.targetedPermanent layer target) &&
    (evoSubcards stacked host).contains (.physical material) &&
    (evoSubcards result host).isEmpty == gained &&
    (result.zone (.player opponent .permanent)).any (fun id =>
      (result.obj? id).any (fun o => o.owner == payer && o.controller == opponent &&
        o.kind.cardId? == some (item cost).id)) == gained &&
    (result.zone (.player payer .permanent)).contains other

private def noDeclaration (ally : Bool) : Option Bool := do
  let (s, host, _) ← equipped
  let (s, _) ← placeCard s payer .permanent (item (if ally then 0 else 2))
  let defended ← enterDefense s host ally
  return defended.pendingTriggers.isEmpty && (defended.zone .stack).isEmpty

private def gainStackItem : Option Bool := do
  let (s, host, _) ← equipped
  let (s, target) ← addObject s .stack
    { kind := .card ⟨s.nextId⟩ (item 0).id, owner := payer, controller := payer, timestamp := ⟨0⟩ }
  let s := { s with layerMeta := s.layerMeta.insert target.n { controller := payer } }
  let (gained, events, _) := execPrim s opponent host [] (.permanentControl (.gainLowCostItem (.seated payer) target))
  return (controlledLowCostItems s payer).contains target &&
    gained.zone .stack == [target] &&
    (gained.obj? target).any (fun o => o.owner == payer && o.controller == opponent) &&
    (gained.layerMeta[target.n]?).any (·.controller == opponent) &&
    events == [.changedControl target payer opponent]

#guard HVY.HVY_248_B.wfBool
#guard targetAndResolve 0 true false == some true
#guard targetAndResolve 1 false false == some true
#guard targetAndResolve 1 true true == some true
#guard noDeclaration false == some true
#guard noDeclaration true == some true
#guard gainStackItem == some true

end FabTest.EvoMagneto

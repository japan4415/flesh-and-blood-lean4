module

import FabCards.UPR
import FabTest.CruSimulationFixtures
meta import FabCards.UPR
meta import FabTest.CruSimulationFixtures

namespace FabTest.IceAfflictions

open Fab FabCards FabTest.CruSimulationFixtures

private def third : PlayerId := ⟨2⟩

private def attack (printed : Bool) : CardDef :=
  { id := ⟨if printed then "Fixture printed Go Again" else "Fixture gained Go Again"⟩
    front := {
      name := if printed then "Fixture printed Go Again" else "Fixture gained Go Again"
      types := [.action], subtypes := [.attack], cost := some { actionPoints := 1 },
      power := some 4, keywords := if printed then [.goAgain] else [] } }

private def board (multiplayer : Bool := false) : GameState :=
  let players := if multiplayer then [payer, opponent, third] else [payer, opponent]
  let initial : GameState := {
    config := if multiplayer then { format := .upf, mode := .upf 3 } else .ccDuel,
    cards := ⟨[UPR.UPR_126_B, UPR.UPR_139_B, ELE.ELE_111, attack true, attack false]⟩,
    active := some payer, turn := 4, phase := .actionPhase, turnOrder := players,
    pending := [.priority payer 0] }
  players.foldl (fun s p => (s.setLife p 30).setPool p { resources := 9, actionPoints := 3 }) initial

private def act (p : PlayerId) (kind : ActionKind) : Action := ⟨.player p, kind⟩

private def playAffliction (card : CardDef) (multiplayer : Bool) : Option Bool := do
  let (s, hand) ← placeInHand (board multiplayer) payer card
  let declared ← runActions s [act payer (.playCard hand)]
  let [layer] := declared.zone .stack | none
  let resolves ← runActions declared (passBoth ++ if multiplayer then [act third .pass] else [])
  let (finished, events) ← if multiplayer then
    (step 64 resolves (act payer (.pickHeroTarget third))).toOption
  else some (resolves, [])
  let recipient := if multiplayer then third else opponent
  let [installed] := finished.zone (.player recipient .permanent) | none
  return card.front.wfBool && (declared.obj? layer).any (·.controller == payer) &&
    (finished.obj? installed).any (fun obj => obj.controller == recipient && obj.owner == payer) &&
    (finished.zone (.player payer .permanent)).isEmpty &&
    (!multiplayer || legalActions resolves == [act payer (.pickHeroTarget opponent), act payer (.pickHeroTarget third)]) &&
    events.all (fun | .targetedHero .. => false | _ => true)

#guard [UPR.UPR_126_B, UPR.UPR_139_B].all fun card =>
  playAffliction card true == some true && playAffliction card false == some true

private def endPhase (s : GameState) (active : PlayerId) : Option GameState :=
  (advance 64 { s with
    active := some active, combat := none
    pending := [.endPhaseStart active] } []).toOption.map Prod.fst

private def hypothermia (printed : Bool) : Option Bool := do
  let (s, hand) ← placeInHand (board false) opponent (attack printed)
  let opening := { s with active := some opponent, pending := [.priority opponent 0] }
  let state ← runActions opening (act opponent (.playCard hand) :: passBoth.reverse)
  let link ← state.combat.bind CombatChain.activeLink?
  let ref ← link.attack
  let bonus := applyChainLinkMod state opponent ref [] .self_ (.grantKeyword .goAgain) .thisChainLink
  let (entered, aura) ← addObject bonus (.player opponent .permanent)
    { kind := .card ⟨bonus.nextId⟩ UPR.UPR_139_B.id, owner := payer, controller := opponent,
      timestamp := ⟨bonus.nextTimestamp⟩ } .top
  let changed ← entered.combat.bind CombatChain.activeLink?
  let ownEnd ← endPhase entered opponent
  let [trigger] := ownEnd.pendingTriggers | none
  let expired ← runActions ownEnd [act opponent (.pickTriggerStart opponent), act opponent (.pickTrigger trigger.id)]
  return (bonus.combat.bind CombatChain.activeLink?).any (fun l => linkHasKeyword bonus l .goAgain) &&
    linkHasKeyword entered changed .goAgain == printed &&
    (expired.zone (.player payer .graveyard)).length == 1 &&
    expired.locate aura == none

#guard hypothermia true == some true && hypothermia false == some true

private def frostHex : Option Bool := do
  let card := UPR.UPR_126_B
  let (s, first) ← placeInHand (board false) payer card
  let (s, second) ← placeInHand s payer card
  let installed ← runActions s (act payer (.playCard first) :: passBoth ++ act payer (.playCard second) :: passBoth)
  let frozen := createTokens (createTokens installed opponent ELE.ELE_111.id 2) payer ELE.ELE_111.id 1
  let ending ← endPhase frozen opponent
  let fire := ending.pendingTriggers.filter fun trigger =>
    match trigger.effect with
    | .prim (.dealDamage .arcane .controller (.const 1) true) => true
    | _ => false
  let destroys := ending.pendingTriggers.filter fun trigger =>
    trigger.effect == .prim (.destroy .self_)
  let ordered ← runActions ending [act opponent (.pickTriggerStart opponent)]
  let settled ← runActions ordered ((fire ++ destroys).map (fun t => act opponent (.pickTrigger t.id)))
  return fire.length == 4 && destroys.length == 2 &&
    fire.all (fun trigger => (frozen.objectFace? trigger.source).any (·.name == "Frostbite")) &&
    settled.lifeOf opponent == 26 && settled.lifeOf payer == 30 &&
    controlledPermanentCount settled opponent ELE.ELE_111.id == 0 &&
    controlledPermanentCount settled payer ELE.ELE_111.id == 1

#guard frostHex == some true

end FabTest.IceAfflictions

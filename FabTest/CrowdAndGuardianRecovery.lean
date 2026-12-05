module

import FabCards.MPW
import FabCards.PEN
import FabTest.CruSimulationFixtures
meta import FabCards.MPW
meta import FabCards.PEN
meta import FabTest.CruSimulationFixtures

namespace FabTest.CrowdAndGuardianRecovery

open Fab FabCards FabTest.CruSimulationFixtures

private def sample (power : Int) : CardDef :=
  let name := "Cheer fixture " ++ toString power
  { id := ⟨name⟩
    front := {
      name
      types := [.action]
      subtypes := [.attack]
      cost := some { actionPoints := 1 }
      pitch := some 2
      power := some power } }

private def equipment : CardDef :=
  { id := ⟨"Never Yield equipment"⟩
    front := { name := "Never Yield equipment", types := [.equipment], subtypes := [.head], defense := some 3 } }

private def board (cards : List CardDef) : GameState :=
  let initial : GameState :=
    { config := .ccDuel, cards := ⟨[sample 6, sample 5, equipment, SUP.SUP_241] ++ cards⟩,
      active := some payer, turn := 4, turnOrder := [payer, opponent], phase := .actionPhase,
      pending := [.priority payer 0] }
  ((initial.setLife payer 40).setLife opponent 40).setPool payer { actionPoints := 1, resources := 0 }

private def act (choice : ActionKind) : Action := ⟨.player payer, choice⟩

private def tuffnut (card : CardDef) (power : Option Int) : Option Bool := do
  let (s, hero) ← placeCard (board [card]) payer .hero card
  let s ← match power with
    | none => some s
    | some amount => (placeCard s payer .deck (sample amount)).map Prod.fst
  let activated ← runActions s (act (.activateAbility hero 0) :: passBoth)
  let cheers := power == some 6
  let result ← if cheers then resolveSingleTrigger activated else some activated
  return card.wfBool && (result.obj? hero).any (·.tapped) &&
    (result.poolOf payer).resources == (if power.isSome then 2 else 0) &&
    result.crowdResponsesThisTurn.contains (payer, .cheer) == cheers &&
    controlledPermanentCount result payer SUP.SUP_241.id == (if cheers then 1 else 0)

#guard [SUP.SUP_001, SUP.SUP_002].all fun card =>
  [none, some 5, some 6].all fun power => tuffnut card power == some true

private def kick (player : PlayerId) (lower accept : Bool) : Option Bool := do
  let card := PEN.PEN_288
  let (s, id) ← placeCard (board [card]) payer .legs card
  let s := s.setLife payer (if lower then 35 else 40)
  let response := Frame.run player id false [] [.prim (.crowdRespond (.player .controller) .cheer)]
  let (heard, _) ← (advance 64 { s with pending := response :: .flushTriggers :: s.pending } []).toOption
  let offered ← if player == payer then resolveSingleTrigger heard else some heard
  let finished ← if player == payer && lower then runActions offered [act (.pickMay accept)] else some offered
  let gained := player == payer && lower && accept
  return card.wfBool && heard.pendingTriggers.length == (if player == payer then 1 else 0) &&
    (finished.locate id).isNone == gained && (finished.poolOf payer).actionPoints == (if gained then 2 else 1)

#guard [payer, opponent].all fun player => [true, false].all fun lower => [true, false].all fun accept =>
  kick player lower accept == some true

private def neverYield (hasHand lower fewer : Bool) : Option Bool := do
  let card := DYN.DYN_029_B
  let (s, aura) ← placeCard (board [card]) payer .permanent card
  let (s, ours) ← placeCard s payer .head equipment
  let (s, _) ← placeCard s opponent .head equipment
  let s := updateSingleObject (s.setLife payer (if lower then 35 else 40)) ours (·.addCounterVal .minusOneDefense 1)
  let s ← if fewer then (placeCard s opponent .arms equipment).map Prod.fst else some s
  let s ← if hasHand then (placeInHand s payer (sample 5)).map Prod.fst else some s
  let (s, top) ← placeCard s payer .deck (sample 6)
  let (offered, _) ← (advance 64 { s with pending := [.startPhaseWork payer] } []).toOption
  let [trigger] := offered.pendingTriggers | none
  let paid ← runActions offered [act (.pickTriggerStart payer), act (.pickTrigger trigger.id)]
  let result ← match paid.pending.head? with
    | some (.chooseModal _ _ _ _ _ _) => runActions paid [act (.pickMode 0)]
    | _ => some paid
  return card.wfBool && result.locate aura == none && (result.locate top).isNone == !hasHand &&
    result.lifeOf payer == (if lower then 37 else 40) &&
    (result.obj? ours).any (fun obj => obj.counterCount .minusOneDefense == if fewer then 0 else 1)

#guard [true, false].all fun hasHand => [true, false].all fun lower => [true, false].all fun fewer =>
  neverYield hasHand lower fewer == some true


private def plainAura : CardDef :=
  { id := ⟨"Counter fixture aura"⟩
    front := {
      name := "Counter fixture aura", types := [.action], subtypes := [.aura],
      cost := some { actionPoints := 1 } } }

private def pleiades (hero : CardDef) (accept : Bool) : Option Bool := do
  let aura := SUP.SUP_207_B
  let kind := SUP.suspenseCounter
  let (s, id) ← placeCard (board [hero, aura, plainAura, SUP.SUP_239]) payer .hero hero
  let (s, donor) ← placeCard s payer .permanent plainAura
  let (s, recipient) ← placeCard s payer .permanent aura
  let (s, other) ← placeCard s opponent .permanent aura
  let s := updateSingleObject s donor (·.addCounterVal kind 1)
  let s := updateSingleObject s other (·.addCounterVal kind 2)
  let activate := act (.activateAbility id 0 (some donor))
  let actions := legalActions s
  let offered ← runActions s (activate :: passBoth)
  let finished ← runActions offered [act (.pickMode (if accept then 1 else 0))]
  let cheer := Frame.run payer id false [] [.prim (.crowdRespond (.player .controller) .cheer)]
  let (heard, _) ← (advance 64 { finished with pending := cheer :: .flushTriggers :: finished.pending } []).toOption
  let result ← resolveSingleTrigger heard
  return hero.wfBool &&
    actions.contains activate &&
    !actions.contains (act (.activateAbility id 0 (some other))) &&
    !actions.contains (act (.activateAbility id 0 (some recipient))) &&
    !actions.contains (act (.activateAbility id 0)) &&
    (offered.obj? id).any (·.tapped) &&
    (offered.obj? donor).any (fun obj => obj.counterCount kind == 0) &&
    (result.obj? recipient).any (fun obj => obj.counterCount kind == if accept then 1 else 0) &&
    (result.obj? other).any (fun obj => obj.counterCount kind == 2) &&
    controlledPermanentCount result payer SUP.SUP_239.id == 1

#guard [SUP.SUP_009, SUP.SUP_010].all fun card =>
  [true, false].all fun accept => pleiades card accept == some true

private def emptySuspense : Option Bool := do
  let hero := SUP.SUP_010
  let aura := SUP.SUP_207_B
  let (s, id) ← placeCard (board [hero, aura]) payer .hero hero
  let (s, donor) ← placeCard s payer .permanent aura
  let s := updateSingleObject s donor (·.addCounterVal SUP.suspenseCounter 1)
  let paid ← runActions s [act (.activateAbility id 0 (some donor))]
  let destroyed ← resolveSingleTrigger paid
  let finished ← runActions destroyed passBoth
  return paid.pendingTriggers.length == 1 && finished.locate donor == none &&
    (finished.obj? id).any (·.tapped) && (finished.zone .stack).isEmpty

#guard emptySuspense == some true

private def weapon (sword : Bool) : CardDef :=
  let name := if sword then "Counter fixture Sword" else "Counter fixture Dagger"
  { id := ⟨name⟩
    front := {
      name, types := [.weapon], subtypes := [if sword then .sword else .dagger, .oneHanded],
      power := some 2, abilities := [WTR.weaponAttackAbility 0] } }

private def paragon (sword : Bool) (counters : Nat) : Option Bool := do
  let plate := MPW.MPW_009
  let (s, gear) ← placeCard (board [plate, weapon true, weapon false]) payer .chest plate
  let (s, attacking) ← placeCard s payer .weapon (weapon sword)
  let (s, idle) ← placeCard s payer .weapon (weapon true)
  let s := updateSingleObject (updateSingleObject s idle (·.addCounterVal .plusOnePower 1)) attacking
    (·.addCounterVal .plusOnePower counters)
  let before ← runActions s (act (.attackWeapon attacking) :: (passBoth ++ passBoth))
  let defending := Action.mk (.player opponent) .defendDone
  let reaction ← runActions before (defending :: passBoth)
  let link ← reaction.combat.bind CombatChain.activeLink?
  let source ← link.attackSource
  let activate := act (.activateAbility gear 0 (some source))
  let allowed := sword && counters > 0
  let funded ← if allowed then runActions reaction (activate :: passBoth) else some reaction
  let nextLink ← funded.combat.bind CombatChain.activeLink?
  let actions := legalActions reaction
  return plate.wfBool && plate.front.keywords.contains .temper &&
    actions.contains activate == allowed &&
    !actions.contains (act (.activateAbility gear 0 (some idle))) &&
    link.attack.all (fun proxy => !actions.contains (act (.activateAbility gear 0 (some proxy)))) &&
    (funded.obj? gear).any (·.tapped) == allowed &&
    (funded.poolOf payer).resources == (if allowed then 1 else 0) &&
    linkAttackPower funded nextLink == 2 + Int.ofNat (if allowed then counters - 1 else counters)

#guard [true, false].all fun sword =>
  [0, 2].all fun counters => paragon sword counters == some true

end FabTest.CrowdAndGuardianRecovery

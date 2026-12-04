module

import FabCards.PEN
import FabTest.CruSimulationFixtures
meta import FabCards.PEN
meta import FabTest.CruSimulationFixtures

namespace FabTest.PenEquipmentRulings

open Fab FabCards FabTest.CruSimulationFixtures

private def board (cards : List CardDef) : GameState :=
  let s : GameState := {
    config := .ccDuel, cards := ⟨cards⟩, active := some payer, turn := 4
    phase := .actionPhase, turnOrder := [payer, opponent], pending := [.priority payer 0] }
  ((s.setLife payer 30).setLife opponent 30).setPool payer { resources := 5, actionPoints := 1 }

private def act (kind : ActionKind) : Action := ⟨.player payer, kind⟩

private def perform (s : GameState) (effect : Effect) (player : PlayerId := opponent) :
    Option GameState :=
  ((advance 96 { s with pending := .run player ⟨0⟩ false [] [effect] :: s.pending } []).toOption).map Prod.fst

private def resolveEndPhase (s : GameState) : Option GameState := do
  let (ending, _) ← (advance 64 (beginEndPhase s payer []) []).toOption
  if ending.pendingTriggers.isEmpty then some ending else
    runActions ending (act (.pickTriggerStart payer) ::
      ending.pendingTriggers.map (fun trigger => act (.pickTrigger trigger.id)))

private def damage (s : GameState) (kind : DamageKind) (amount : Nat) : Option GameState :=
  perform s (.prim (.dealDamage kind (.seated payer) (.const (Int.ofNat amount))))

private def dagger : CardDef := {
  id := ⟨"Sleeves fixture dagger"⟩
  front := { name := "Sleeves fixture dagger", types := [.weapon], subtypes := [.dagger], power := some 1 } }

private def ninja : CardDef := {
  id := ⟨"Sleeves fixture attack"⟩
  front := { name := "Sleeves fixture attack", types := [.action], subtypes := [.attack]
             supertypes := [.class_ .ninja], power := some 3 } }

private def sleeves (hit : Bool) : Option Bool := do
  let (s, gear) ← placeCard (board [PEN.PEN_032, dagger, ninja]) payer .arms PEN.PEN_032
  let (s, committed) ← placeCard s payer .weapon dagger
  let (s, free) ← placeCard s payer .weapon dagger
  let (s, attack) ← addObject s .combatChain {
    kind := .card ⟨s.nextId⟩ ninja.id, owner := payer, controller := payer, timestamp := ⟨0⟩ }
  let link : ChainLink := {
    linkId := ⟨42⟩, attacker := payer, defender := opponent, attack := some attack
    defending := [committed], attackLki := captureLki s attack payer }
  let ready := { s with combat := some { step := .reaction, links := [link] } }
  let choosing ← runActions ready [act (.activateAbility gear 0 (some attack))]
  let paid ← runActions choosing [act (.pickObjectTarget free)]
  let resolved ← runActions paid passBoth
  let active ← resolved.combat.bind CombatChain.activeLink?
  let finalLink := { active with hit }
  let endingState := { resolved with
    combat := some { step := .damage, links := [finalLink] }
    pending := [.combatStep .resolution attack] }
  let (ending, _) ← (advance 64 endingState []).toOption
  let done ← if ending.pendingTriggers.isEmpty then some ending else resolveSingleTrigger ending
  return !(legalActions choosing).contains (act (.pickObjectTarget committed)) &&
    (paid.locate free).isNone && (paid.locate committed).isSome &&
    (paid.obj? gear).any (·.tapped) && linkAttackPower resolved active == 4 &&
    resolved.delayedTriggers.any (fun delay => delay.source == gear &&
      delay.watch == .combatLinkResolves link.linkId && delay.onlyIfLinkMissed) &&
    (done.locate gear).isSome == hit

private def driver : CardDef := {
  id := ⟨"Vizier fixture driver"⟩
  front := { name := "Hyper Driver", types := [.action], subtypes := [.item] } }

private def replacement? (s : GameState) (test : ReplacementAction → Bool) : Option Nat :=
  match (s.pending[1]? : Option Frame) with
  | some (Frame.arcaneDamage _ options _ _ _) => (options.find? (fun effect => test effect.action)).map (·.id)
  | _ => none

private def vizier : Option Bool := do
  let (s, _) ← placeCard (board [PEN.PEN_058, driver]) payer .head PEN.PEN_058
  let addDriver (state : GameState) := addObject state (.player payer .permanent) {
    kind := .card ⟨state.nextId⟩ driver.id, owner := payer, controller := payer
    timestamp := ⟨0⟩, extraCounters := [("steam", 2)] }
  let (s, first) ← addDriver s
  let (s, second) ← addDriver s
  let physical ← damage s .physical 3
  let offered ← damage s .arcane 3
  let counter (id : ObjId) : ReplacementAction → Bool
    | .controlledCounterPrevent card .steam 2 _ => card == id
    | _ => false
  let firstChoice ← replacement? offered (counter first)
  let secondChoice ← replacement? offered (counter second)
  let arcane ← replacement? offered (· == .arcaneBarrierPrevent 1)
  let used ← runActions offered [act (.pickReplacement (some secondChoice))]
  let settled ← runActions used [act (.pickReplacement (some arcane))]
  return physical.lifeOf payer == 27 &&
    !(legalActions used).contains (act (.pickReplacement (some firstChoice))) &&
    settled.lifeOf payer == 29 && (settled.poolOf payer).resources == 4 &&
    (settled.obj? first).any (fun card => card.counterCount .steam == 2) &&
    (settled.obj? second).any (fun card => card.counterCount .steam == 1)

private def aura (cost : Nat) : CardDef := {
  id := ⟨"Haunt fixture Aura " ++ toString cost⟩
  front := {
    name := "Haunt fixture Aura", types := [.action], subtypes := [.aura], cost := some { resources := cost } } }

private def haunt (cost : Nat) : Option Bool := do
  let (s, gear) ← placeCard (board [PEN.PEN_095, aura cost]) payer .arms PEN.PEN_095
  let (s, target) ← placeCard s payer .graveyard (aura cost)
  let (s, enemy) ← placeCard s opponent .graveyard (aura cost)
  let activation := act (.activateAbility gear 0 (some target))
  let paid ← runActions s [activation]
  let done ← runActions paid passBoth
  return (activationPlan? s payer gear 0 (some enemy)).isNone &&
    (paid.locate gear).isNone && (paid.poolOf payer).resources == 5 - (2 * cost + 1) &&
    (done.zone (.player payer .hand)).any (fun id => (done.cardDefOf? id).any (·.id == (aura cost).id)) &&
    (done.locate enemy).isSome

private def touch (amount discount : Nat) : Option Bool := do
  let (s, gear) ← placeCard (board [PEN.PEN_122]) payer .arms PEN.PEN_122
  let s := { s with activeEffects := [{
    id := 0, source := gear, controller := payer, target := .obj gear
    op := .discountActivationFromSource discount, duration := .thisTurn, timestamp := ⟨1⟩ }] }
  let offered ← runActions s [act (.activateAbility gear 0)]
  let declared ← runActions offered [act (.pickVariableResources (some amount))]
  let resolved ← runActions declared passBoth
  let struck ← damage resolved .arcane 4
  let ended ← resolveEndPhase resolved
  return (s.characteristics gear).all (fun chars => !(chars.keywords.contains (.ward amount))) &&
    (declared.obj? gear).any (·.tapped) && (declared.poolOf payer).resources == 5 - (amount - discount) &&
    !(legalActions offered).contains (act (.pickVariableResources (some (6 + discount)))) &&
    (resolved.characteristics gear).any (fun chars => chars.keywords.contains (.ward amount)) &&
    struck.lifeOf payer == 26 + Int.ofNat amount && (struck.locate gear).isNone &&
    (ended.locate gear).isNone

private def ally : CardDef := {
  id := ⟨"Puppetry fixture Ally"⟩
  front := { name := "Puppetry fixture Ally", types := [.action], subtypes := [.ally], life := some 2 } }

private def puppetry (accept : Bool) : Option Bool := do
  let (s, gear) ← placeCard (board [PEN.PEN_151, ally]) payer .arms PEN.PEN_151
  let (s, corpse) ← placeCard s payer .graveyard ally
  let (s, held) ← placeInHand s payer ally
  let [(trigger, false)] ← some (defendingCardTriggers s payer gear) | none
  let choosing ← perform s trigger.effect payer
  let resolved ← runActions choosing [act (.pickMode (if accept then 1 else 0))]
  let done ← resolveEndPhase resolved
  return ((resolved.zone (.player payer .permanent)).length == 1) == accept &&
    (resolved.locate corpse).isNone == accept && (resolved.locate held).isSome &&
    (done.zone (.player payer .permanent)).isEmpty && (done.locate held).isNone == accept

private def solray : Option Bool := do
  let (s, gear) ← placeCard (board [PEN.PEN_180, ally]) payer .chest PEN.PEN_180
  let (s, first) ← placeCard s payer .soul ally
  let (s, second) ← placeCard s payer .soul ally
  let soul (id : ObjId) : ReplacementAction → Bool
    | .soulCardPrevent card _ => card == id
    | _ => false
  let physical ← damage s .physical 3
  let choice ← replacement? physical (soul first)
  let one ← runActions physical [act (.pickReplacement (some choice))]
  let arcane ← damage one .arcane 2
  let choice ← replacement? arcane (soul second)
  let two ← runActions arcane [act (.pickReplacement (some choice))]
  let ended ← resolveEndPhase two
  return two.delayedTriggers.length == 2 && one.lifeOf payer == 28 && (one.zone (.player payer .soul)).length == 1 &&
    two.lifeOf payer == 27 && (two.zone (.player payer .banished)).length == 2 &&
    (two.locate gear).isSome && (ended.locate gear).isNone

private def vestige : Option Bool := do
  let (s, _) ← placeCard (board [PEN.PEN_191, TCC.TCC_107]) payer .chest PEN.PEN_191
  let gain (player : PlayerId) (amount : Nat) := Effect.prim (.gainLife (.seated player) (.const (Int.ofNat amount)))
  let own ← perform s (gain payer 1)
  let first ← perform own (gain opponent 2)
  let second ← perform first (gain opponent 3)
  return own.lifeOf payer == 31 && first.lifeOf payer == 29 && first.lifeOf opponent == 30 &&
    controlledPermanentCount first payer TCC.TCC_107.id == 2 &&
    second.lifeOf payer == 29 && second.lifeOf opponent == 33 &&
    controlledPermanentCount second payer TCC.TCC_107.id == 2

private def instant : CardDef := {
  id := ⟨"Aegis fixture Instant"⟩
  front := { name := "Aegis fixture Instant", types := [.instant], cost := some {} } }

private def aegis : Option Bool := do
  let (s, gear) ← placeCard (board [PEN.PEN_239, instant, ally]) payer .chest PEN.PEN_239
  let (s, held) ← placeInHand s payer instant
  let (s, action) ← placeInHand s payer ally
  let resolved ← runActions s (act (.activateAbility gear 0) :: passBoth)
  let shielded ← runActions resolved (act (.activateAbility held 0) :: passBoth)
  let one ← damage shielded .physical 1
  let two ← damage one .arcane 2
  return (resolved.locate gear).isNone && (activationPlan? resolved payer action 0 none).isNone &&
    (shielded.locate held).isNone && !shielded.cardPlaysThisTurn.any (fun play => play.names.contains instant.front.name) &&
    one.lifeOf payer == 30 && two.lifeOf payer == 29

private def scales (exposed accept : Bool) : Option Bool := do
  let (s, gear) ← placeCard (board [PEN.PEN_253, ELE.ELE_111]) payer .chest PEN.PEN_253
  let creator := opponent
  let effect := if exposed then
    Effect.prim (.equipmentOperation (.createFrostbiteAt (.eachOf (.seated payer)) none))
    else .prim (.createToken (.seated payer) ELE.ELE_111.id 2)
  let choosing ← perform s effect creator
  let resolved ← runActions choosing [act (.pickMode (if accept then 1 else 0))]
  let tokens := (activationArenaZones resolved).flatMap resolved.zone |>.filter (fun id =>
    (resolved.cardDefOf? id).any (·.id == ELE.ELE_111.id))
  return (resolved.locate gear).isNone == accept &&
    tokens.length == (if accept then 0 else if exposed then 3 else 2) &&
    tokens.all (fun id => (resolved.obj? id).any (fun card => card.owner == creator && card.controller == payer))

private def lineCrossers : Option Bool := do
  let (s, gear) ← placeCard (board [PEN.PEN_300]) payer .arms PEN.PEN_300
  let (both, _) ← placeCard s opponent .arms PEN.PEN_300
  let smaller := s.setLife opponent 29
  let bigger := s.setLife opponent 31
  let lost := { s with activeEffects := [{
    id := 0, source := gear, controller := opponent, target := .obj gear
    op := .loseAllAbilities, duration := .thisTurn, timestamp := ⟨1⟩ }] }
  return s.lifeOf payer == s.lifeOf opponent && s.lifeLessThan opponent payer &&
    !s.lifeLessThan payer opponent && smaller.lifeLessThan opponent payer &&
    bigger.lifeLessThan payer opponent && !bigger.lifeLessThan opponent payer &&
    s.matchesLifeOrdering payer opponent .gt && s.matchesLifeOrdering payer opponent .eq &&
    [.lt, .eq, .gt].all (both.matchesLifeOrdering payer opponent) &&
    (uniqueLifeExtreme? both true).isNone && !lost.lifeLessThan opponent payer

#guard [PEN.PEN_032, PEN.PEN_058, PEN.PEN_095, PEN.PEN_122, PEN.PEN_151, PEN.PEN_180,
    PEN.PEN_191, PEN.PEN_239, PEN.PEN_253, PEN.PEN_300].all (fun card => card.wfBool &&
      (PEN.penCards.find? (·.id == card.id)).any (·.status == .full))

#guard [false, true].all fun hit => sleeves hit == some true
#guard vizier == some true
#guard [0, 2].all fun cost => haunt cost == some true
#guard [(0, 0), (2, 0), (2, 1)].all fun (amount, discount) => touch amount discount == some true
#guard [false, true].all fun accept => puppetry accept == some true
#guard solray == some true
#guard vestige == some true
#guard aegis == some true
#guard [false, true].all fun exposed => [false, true].all fun accept => scales exposed accept == some true
#guard lineCrossers == some true

end FabTest.PenEquipmentRulings

module

import Fab.Rules.Setup
import FabCards.MPG
import FabTest.CruSimulationFixtures
meta import Fab.Rules.Setup
meta import FabCards.MPG
meta import FabTest.CruSimulationFixtures

namespace FabTest.SmashPalaceNextEvents

open Fab FabCards FabTest.CruSimulationFixtures

private def attackCard : CardDef :=
  { id := ⟨"Smash Palace test attack"⟩
    front := {
      name := "Test attack", types := [.action], subtypes := [.attack]
      power := some 4, defense := some 2, cost := some { resources := 2, actionPoints := 1 } } }

private def events : List CardDef := [
  MPG.SMP_012, MPG.SMP_013, MPG.SMP_014, MPG.SMP_015, MPG.SMP_016,
  MPG.SMP_017, MPG.SMP_018, MPG.SMP_019, MPG.SMP_020, MPG.SMP_021 ]

private def board (active : PlayerId := payer) (seats : List PlayerId := [payer, opponent])
    (extra : List CardDef := []) : GameState :=
  let s : GameState := {
    config := { format := .upf, mode := .upf seats.length, smashPalace := true }
    cards := ⟨attackCard :: DYN.DYN_243 :: events ++ extra⟩
    phase := .startPhase, turn := 5, active := some active, turnOrder := seats }
  seats.foldl (fun state player => state.setLife player 30) s

private def passes (s : GameState) : List Action :=
  (rotateTurnOrderFrom s.turnOrder (s.active.getD payer)).map fun player => ⟨.player player, .pass⟩

private def act (p : PlayerId) (kind : ActionKind) : Action := ⟨.player p, kind⟩

private def cardsIn (s : GameState) (zone : Zone) : List CardId :=
  (s.zone zone).filterMap fun id => (s.cardDefOf? id).map (·.id)

private def openEvents (s : GameState) (cards : List CardDef) : Option GameState := do
  let waiting ← addPalaceEvents s (s.nextId + 100) (cards.map (·.id))
  let (opened, _) ← (advance 128 { waiting with pending := [.actionPhaseStart (s.active.getD payer)] } []).toOption
  return opened

private def resolveEvent (s : GameState) (cards : List CardDef) : Option GameState := do
  let opened ← openEvents s cards
  runActions opened (passes opened)

private def shuffleNext : Option Bool := do
  let opened ← openEvents (board opponent) [MPG.SMP_012, MPG.SMP_017, MPG.SMP_019]
  let shuffling ← runActions opened (passes opened)
  let .chanceShuffle .eventDeck :: _ ← some shuffling.pending | none
  let flipped ← runActions shuffling [⟨.chance, .shuffleOrder ((shuffling.zone .eventDeck).reverse)⟩]
  let next ← (flipped.zone .stack).head?
  let finished ← runActions flipped (passes flipped)
  return cardsIn shuffling .eventDeck == [MPG.SMP_017.id, MPG.SMP_019.id] &&
    cardsIn flipped .stack == [MPG.SMP_019.id] &&
    (flipped.layerMeta.get? next.n).any (·.controller == opponent) &&
    cardsIn flipped .eventDeck == [MPG.SMP_017.id, MPG.SMP_012.id] &&
    cardsIn finished .eventDeck == [MPG.SMP_017.id, MPG.SMP_012.id, MPG.SMP_019.id] &&
    finished.lifeOf opponent == 33 && (finished.zone .stack).isEmpty

private def healingWithHand : Option Bool := do
  let (s, _) ← placeInHand (board opponent) opponent attackCard
  let done ← resolveEvent s [MPG.SMP_019]
  return done.lifeOf opponent == 31 && done.lifeOf payer == 30

private def ordinaryEquipment (event : CardDef) : CardDef := {
  id := ⟨"Occupied test slot"⟩
  front := { event.front with name := "Occupied test slot", types := [.equipment], keywords := [] } }

private def equipChoice (card : CardDef) (zone : ZoneKind) (accepted occupied : Bool) : Option Bool := do
  let other := ordinaryEquipment card
  let s := board opponent (extra := [other])
  let s ← if occupied then (placeCard s opponent zone other).map Prod.fst else some s
  let choosing ← resolveEvent s [card, MPG.SMP_019]
  let done ← if occupied then some choosing else runActions choosing [act opponent (.pickMay accepted)]
  let expected := if occupied then [other.id] else if accepted then [card.id] else []
  let equipped := cardsIn done (.player opponent zone)
  let deck := cardsIn done .eventDeck
  return equipped == expected && (done.zone .stack).isEmpty &&
    deck == (if accepted && !occupied then [MPG.SMP_019.id] else [MPG.SMP_019.id, card.id]) &&
    (done.zone (.player opponent zone)).all (fun id => (done.obj? id).any (·.controller == opponent))

private def installEvent (s : GameState) (card : CardDef) (zone : ZoneKind) : Option (GameState × ObjId) := do
  let choosing ← resolveEvent s [card, MPG.SMP_019]
  let installed ← runActions choosing [act opponent (.pickMay true)]
  let source ← (installed.zone (.player opponent zone)).head?
  return (installed, source)

private def useEquipment (card : CardDef) (zone : ZoneKind) : Option Bool := do
  let (equipped, source) ← installEvent (board opponent) card zone
  let (withAttack, attack) ← placeInHand equipped opponent attackCard
  let funds := if card.id == MPG.SMP_016.id then 2 else 0
  let ready := withAttack.setPool opponent { resources := funds, actionPoints := 1 }
  let activated ← runActions ready (act opponent (.activateAbility source 0) :: passes ready)
  let paid ← if card.id == MPG.SMP_017.id then some activated
    else runActions activated [act opponent (.playCard attack)]
  let benefit := if card.id == MPG.SMP_017.id then (paid.poolOf opponent).actionPoints == 2
    else if card.id == MPG.SMP_015.id then
      (paid.zone .stack).length == 1 && (paid.poolOf opponent).resources == 0
    else
      ((paid.zone .stack).head?.bind (fun id => paid.layerMeta.get? id.n)).any (·.attackPowerBonus == 2)
  return benefit && cardsIn activated .eventDeck == [MPG.SMP_019.id, card.id] &&
    (activated.zone (.player opponent zone)).isEmpty

private def helm : Option Bool := do
  let (s, arsenal) ← placeCard (board opponent) opponent .arsenal attackCard
  let (s, _) ← placeCard s opponent .deck attackCard
  let (equipped, source) ← installEvent s MPG.SMP_014 .head
  let choosing ← runActions equipped (act opponent (.activateAbility source 0) :: passes equipped)
  let finish := act opponent (.pickShuffleCard none)
  let done ← runActions choosing [act opponent (.pickShuffleCard (some arsenal)), finish]
  return !(legalActions choosing).contains finish &&
    cardsIn done (.player opponent .hand) == [attackCard.id] &&
    cardsIn done (.player opponent .deck) == [attackCard.id] &&
    (done.zone (.player opponent .arsenal)).isEmpty &&
    cardsIn done .eventDeck == [MPG.SMP_019.id, MPG.SMP_014.id]

private def shield : Option Bool := do
  let (s, source) ← installEvent (board opponent) MPG.SMP_018 .weapon
  let (defended, chain) ← moveObj s source .combatChain .top false
  let (broken, events) := applyEquipmentWear defended chain
  return (objEffectiveDefense defended chain == some 2) && events.contains (.destroyed chain) &&
    cardsIn broken .eventDeck == [MPG.SMP_019.id, MPG.SMP_018.id] &&
    (broken.zone (.player payer .graveyard)).isEmpty &&
    (broken.zone (.player opponent .graveyard)).isEmpty

private def retainedUntilControllerLeaves : Option Bool := do
  let (s, source) ← installEvent (board opponent) MPG.SMP_017 .legs
  let present := cleanupEliminatedObj s payer source
  let returned := cleanupEliminatedObj present opponent source
  return present.locate source == some (.player opponent .legs) &&
    (returned.zone (.player opponent .legs)).isEmpty &&
    cardsIn returned .eventDeck == [MPG.SMP_019.id, MPG.SMP_017.id]

private def wager (hit : Bool) : Option Bool := do
  let (s, held) ← placeInHand (board) payer attackCard
  let withFund := s.setPool payer { actionPoints := 1, resources := 2 }
  let active ← resolveEvent withFund [MPG.SMP_013]
  let triggered ← runActions active (act payer (.playCard held) :: passes active)
  let armed ← resolveSingleTrigger triggered
  let link ← armed.combat.bind CombatChain.activeLink?
  let attack ← link.attack
  let rewarded := finishCombatDamage armed attack (if hit then 1 else 0) []
  let (offered, _) ← (advance 64 rewarded []).toOption
  let done ← resolveSingleTrigger offered
  let gold := DYN.DYN_243.id
  return controlledPermanentCount armed payer gold == 1 && controlledPermanentCount armed opponent gold == 1 &&
    link.pendingWagers.length == 1 &&
    controlledPermanentCount done (if hit then payer else opponent) gold == 2 &&
    controlledPermanentCount done (if hit then opponent else payer) gold == 0

private def reachesAcross : Option Bool := do
  let across : PlayerId := ⟨2⟩
  let fourth : PlayerId := ⟨3⟩
  let (s, held) ← placeInHand (board payer [payer, opponent, across, fourth]) payer attackCard
  let opened ← openEvents (s.setPool payer { resources := 2 }) [MPG.SMP_020]
  let original := availableAttackRecipients opened payer (some held)
  let ready ← runActions opened (passes opened)
  let announced ← runActions ready [act payer (.playCard held)]
  let far := act payer (.pickHeroTarget across)
  let accepted ← runActions announced [far]
  let fighting ← runActions accepted (passes accepted)
  let link ← fighting.combat.bind CombatChain.activeLink?
  return !original.contains (.hero across) && (legalActions announced).contains far &&
    link.defender == across && linkAttackPower fighting link == 5 &&
    !(availableAttackRecipients fighting payer none).contains (.hero across) &&
    validAttackRecipient fighting payer (.hero across) link.attack link.attack

private def crushing : Option Bool := do
  let ready ← resolveEvent (board) [MPG.SMP_021]
  let deal (s : GameState) (origin target : PlayerId) (amount : Nat) :=
    (applyDamageWithPrevention s target .physical amount (some (origin, ⟨0⟩))).1
  let large := deal ready payer opponent 5
  let empty := deal large payer opponent 0
  let other := deal empty opponent payer 3
  let applied := deal other payer opponent 1
  let consumed := deal applied payer opponent 2
  return large.lifeOf opponent == 25 && empty.lifeOf opponent == 25 &&
    other.lifeOf payer == 27 && applied.lifeOf opponent == 21 && consumed.lifeOf opponent == 19 &&
    applied.activeReplacements.isEmpty

private def crushingLiving : Option Bool := do
  let ally : CardDef := {
    id := ⟨"Smash Palace test target"⟩
    front := { name := "Ally test target", types := [.action], subtypes := [.ally], life := some 7 } }
  let (s, target) ← placeCard (board (extra := [ally])) opponent .permanent ally
  let ready ← resolveEvent s [MPG.SMP_021]
  let damage : Prim := .dealDamageToLiving .physical (.declared target) (.const 2) true
  let (hit, events, _) := execPrim ready payer ⟨0⟩ [] damage
  return (hit.obj? target).any (·.life == some 3) &&
    events.contains (.damageDealtToLivingCard target .physical 4) && hit.activeReplacements.isEmpty

#guard events.all CardDef.wfBool
#guard shuffleNext == some true
#guard healingWithHand == some true
#guard [(MPG.SMP_014, ZoneKind.head), (MPG.SMP_015, .chest), (MPG.SMP_016, .arms),
  (MPG.SMP_017, .legs), (MPG.SMP_018, .weapon)].all fun (card, zone) =>
    equipChoice card zone true false == some true && equipChoice card zone false false == some true &&
      equipChoice card zone true true == some true
#guard helm == some true
#guard useEquipment MPG.SMP_015 .chest == some true
#guard useEquipment MPG.SMP_016 .arms == some true
#guard useEquipment MPG.SMP_017 .legs == some true
#guard shield == some true
#guard retainedUntilControllerLeaves == some true
#guard [true, false].all fun hit => wager hit == some true
#guard reachesAcross == some true
#guard crushing == some true
#guard crushingLiving == some true

end FabTest.SmashPalaceNextEvents

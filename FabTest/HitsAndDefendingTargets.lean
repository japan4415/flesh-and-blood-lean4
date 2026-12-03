module

import FabCards.SEA
import FabCards.SUP
import FabCards.MPW
import FabTest.CruSimulationFixtures
meta import FabCards.SEA
meta import FabCards.SUP
meta import FabCards.MPW
meta import FabTest.CruSimulationFixtures

namespace FabTest.HitsAndDefendingTargets

open Fab FabCards FabTest.CruSimulationFixtures

private def hero (warrior : Bool := false) : CardDef :=
  { id := ⟨if warrior then "Fixture Warrior" else "Fixture hero"⟩
    front := {
      name := "Fixture hero", types := [.hero], life := some 30, intellect := some 4
      supertypes := if warrior then [.class_ .warrior] else [] } }
private def attack : CardDef :=
  { id := ⟨"Fixture attack"⟩
    front := {
      name := "Fixture attack"
      types := [.action]
      subtypes := [.attack]
      power := some 7
      defense := some 2 } }
private def block : CardDef :=
  { id := ⟨"Fixture block"⟩
    front := { name := "Fixture block", types := [.block], defense := some 1 } }
private def otherArrow : CardDef :=
  { attack with
    id := ⟨"Fixture arrow"⟩
    front := { attack.front with name := "Fixture arrow", subtypes := [.attack, .arrow] } }
private def foil := SEA.SEA_042
private def gold := DYN.DYN_243
private def act (kind : ActionKind) : Action := ⟨.player payer, kind⟩
private def defend (kind : ActionKind) : Action := ⟨.player opponent, kind⟩

private def board (cards : List CardDef) (warrior : Bool := false) : Option GameState := do
  let s : GameState := {
    config := .ccDuel, cards := ⟨hero false :: hero true :: attack :: block :: foil :: gold :: cards⟩,
    active := some payer, turn := 6, phase := .actionPhase, turnOrder := [payer, opponent],
    pending := [.priority payer 0] }
  let s := ((s.setLife payer 30).setLife opponent 30).setPool payer { actionPoints := 3, resources := 12 }
  let (s, _) ← placeCard s payer .hero (hero false)
  let (s, _) ← placeCard s opponent .hero (hero warrior)
  return s

private def passPriority (s : GameState) : Option GameState := do
  let action ← (legalActions s).find? (·.kind == .pass)
  runActions s [action]

private def passPair (s : GameState) : Option GameState := passPriority s >>= passPriority

private def moray : Option Bool := do
  let card := SEA.SEA_051_Y
  let ally := SEA.SEA_059_Y
  let s ← board [card, ally]
  let (s, source) ← placeCard s payer .permanent card
  let (s, target) ← placeCard s opponent .permanent ally
  let (s, item) ← placeCard s opponent .permanent foil
  let chosen := act (.activateAbility source 1 (some target))
  let wrong := act (.activateAbility source 1 (some item))
  let ready ← runActions s [chosen]
  let done ← passPair ready
  return !(legalActions s).contains wrong &&
    (ready.obj? source).any (·.tapped) && (ready.poolOf payer).resources == 11 &&
    (done.obj? target).any (fun o => o.counterCount .plusOnePower == 1) &&
    !(legalActions done).contains (act (.activateAbility source 0))

#guard moray == some true

private def trophy (harpoon : Bool) : Option Bool := do
  let card := SEA.SEA_087_Y
  let arrow := if harpoon then SEA.SEA_092_B else otherArrow
  let bow := ARC.ARC_040
  let s ← board [card, arrow, bow]
  let (s, _) ← placeCard s payer .weapon bow
  let (s, ammo) ← placeCard s payer .arsenal arrow
  let (s, _) ← placeCard s payer .deck attack
  let (s, existing) ← placeInHand s payer block
  let (s, prep) ← placeInHand s payer card
  let choosing ← runActions s (act (.playCard prep) :: passBoth)
  let [drawn] := (choosing.zone (.player payer .hand)).filter (· != existing) | none
  let prepared ← runActions choosing [act (.pickDiscardCard drawn)]
  let attacking ← runActions prepared (act (.playCard ammo) :: passBoth)
  let link ← attacking.combat.bind CombatChain.activeLink?
  let defending ← passPair attacking
  let hit ← runActions defending (defend .defendDone :: passBoth ++ passBoth)
  let done ← if harpoon then resolveSingleTrigger hit else some hit
  return (prepared.zone (.player payer .graveyard)).any (fun id => (prepared.cardDefOf? id).any (·.id == attack.id)) &&
    linkAttackPower attacking link == arrow.front.power.getD 0 + 4 &&
    controlledPermanentCount done payer gold.id == (if harpoon then 1 else 0)

#guard [true, false].all fun harpoon => trophy harpoon == some true

private def defenseBoard (s : GameState) : Option (GameState × ObjId × ObjId) := do
  let (s, throwing) ← placeInHand s payer attack
  let (s, action) ← placeInHand s opponent attack
  let (s, nonAction) ← placeInHand s opponent block
  let defending ← runActions s (act (.playCard throwing) :: passBoth ++ passBoth)
  let reaction ← runActions defending [defend (.defendCard action), defend (.defendCard nonAction), defend .defendDone]
  let link ← reaction.combat.bind CombatChain.activeLink?
  let action ← link.defending.find? fun id => (reaction.objectFace? id).any (·.types.contains .action)
  let nonAction ← link.defending.find? fun id => (reaction.objectFace? id).any (·.types.contains .block)
  return (reaction, action, nonAction)

private def platinum : Option Bool := do
  let card := SEA.SEA_194_B
  let s ← board [card]
  let (s, source) ← placeCard s opponent .permanent card
  let (s, _, target) ← defenseBoard s
  let original ← s.combat.bind CombatChain.activeLink?
  let paid ← runActions s [act .pass, defend (.activateAbility source 0 (some target))]
  let [trigger] := paid.pendingTriggers | none
  let triggered ← runActions paid [act (.pickTriggerStart opponent), defend (.pickTrigger trigger.id)]
  let sealed ← passPair triggered
  let done ← passPair sealed
  let link ← done.combat.bind CombatChain.activeLink?
  return cardDefenseOnLink done link target == cardDefenseOnLink s original target + 1

#guard platinum == some true

private def dramatic (card : CardDef) (bonus : Int) : Option Bool := do
  let s ← board [card]
  let (s, action) ← placeInHand s opponent card
  let (s, target, wrong) ← defenseBoard s
  let (s, _) ← placeCard s opponent .deck attack
  let played ← runActions s [act .pass, defend (.playCard action)]
  let queued ← passPair played
  let [trigger] := queued.pendingTriggers | none
  let ordered ← runActions queued [act (.pickTriggerStart opponent)]
  let (announced, events) ← (step 64 ordered (defend (.pickTrigger trigger.id none (some target)))).toOption
  let declaredLayer ← (announced.zone .stack).head?
  let done ← passPair announced
  let link ← done.combat.bind CombatChain.activeLink?
  return (trigger.targetChoices queued) == [(none, some target)] &&
    events.contains (.targetedDefendingCard declaredLayer target) &&
    cardDefenseOnLink done link target == 2 + bonus && cardDefenseOnLink done link wrong == 1 &&
    (done.zone (.player opponent .permanent)).any (fun id => (done.obj? id).any fun obj =>
      obj.counterCount SUP.suspenseCounter == 2)

#guard [(SUP.SUP_198_R, 3), (SUP.SUP_199_Y, 2), (SUP.SUP_200_B, 1)].all fun (card, bonus) =>
  dramatic card bonus == some true

private def arsenalHit (warrior : Bool) : Option Bool := do
  let card := MPW.MPW_059_R
  let sword := WTR.WTR_115
  let s ← board [card, sword] warrior
  let (s, weapon) ← placeCard s payer .weapon sword
  let (s, arsenal) ← placeCard s opponent .arsenal block
  let (s, action) ← placeInHand s payer card
  let prepared ← runActions s (act (.playCard action) :: passBoth)
  let attacking ← runActions prepared (act (.attackWeapon weapon) :: passBoth)
  let link ← attacking.combat.bind CombatChain.activeLink?
  let defending ← passPair attacking
  let hit ← runActions defending (defend .defendDone :: passBoth ++ passBoth)
  let done ← if warrior then resolveSingleTrigger hit else some hit
  return linkAttackPower attacking link == sword.front.power.getD 0 + 4 &&
    (done.zone (.player opponent .arsenal)).contains arsenal == !warrior

#guard [true, false].all fun warrior => arsenalHit warrior == some true

private def bam (discard : Bool) : Option Bool := do
  let card := SEA.SEA_250_Y
  let club := WTR.WTR_003
  let s ← board [card, club]
  let (s, weapon) ← placeCard s payer .weapon club
  let (s, item) ← placeCard s opponent .permanent foil
  let (s, source) ← placeInHand s payer card
  let attackAction := if discard then act (.attackWeapon weapon) else act (.playCard source)
  let ready ← if discard then do
      let paid ← runActions s [act (.activateAbility source 1)]
      let clubTrigger ← resolveSingleTrigger paid
      passPair clubTrigger
    else some s
  let defending ← runActions ready (attackAction :: passBoth ++ passBoth)
  let hit ← runActions defending (defend .defendDone :: passBoth ++ passBoth)
  let done ← resolveSingleTrigger hit
  return done.locate item == none

#guard [true, false].all fun discard => bam discard == some true

end FabTest.HitsAndDefendingTargets

module

import FabTest.CruSimulationFixtures
meta import FabTest.CruSimulationFixtures
import Fab.Rules.Advanced
import FabCards.MON
meta import Fab.Rules.Advanced
meta import FabCards.MON

/-! # Monarch Shadow attacks that interact with soul and banishment -/

namespace FabTest.MonShadowSoulSimulations

open Fab FabTest.CruSimulationFixtures

private def table (cards : List CardDef) : GameState :=
  let base : GameState :=
    { config := GameConfig.ccDuel, cards := ⟨cards⟩, turn := 2, active := some payer
      turnOrder := [payer, opponent], phase := .actionPhase, pending := [.priority payer 0] }
  ((base.setLife payer 20).setLife opponent 20).setPool payer { resources := 5, actionPoints := 1 }

private def play (id : ObjId) : Action := ⟨.player payer, .playCard id⟩

private def combatDamage (state : GameState) : Option GameState :=
  runActions state (⟨.player opponent, .defendDone⟩ :: (passBoth ++ passBoth))

private def strike (name : String) (power : Int) (cost : Nat) (defense : Int := 2) : CardDef :=
  { id := ⟨name⟩
    front := { name, types := [.action], subtypes := [.attack], power := some power
               cost := some { actionPoints := 1, resources := cost }, defense := some defense } }

-- MON206–MON208 banish the successful attack and up to one selected card
-- from the soul of the hero it hit.
private def plunderScenario (attack : CardDef) (hit hasSoul : Bool) (bonus : Int := 0)
    (choose : Bool := true) : Option Bool := do
  let power ← attack.front.power
  let blocker := strike "Test shadow plunder defender" 0 0 7
  let (holding, card) ← placeInHand (table [blocker, attack]) payer attack
  let (withOwnSoul, ownSoul) ← placeCard holding payer .soul blocker
  let (withSoul, eligible) ← if hasSoul then do
      let (placed, first) ← placeCard withOwnSoul opponent .soul blocker
      let (filled, last) ← placeCard placed opponent .soul blocker
      some (filled, some (first, last))
    else some (withOwnSoul, none)
  let (ready, wall) ← placeInHand withSoul opponent blocker
  let defending ← runActions ready (play card :: (passBoth ++ passBoth))
  let link ← defending.combat.bind CombatChain.activeLink?
  let source ← link.attack
  let powered := if bonus == 0 then defending else
    applyChainLinkMod defending payer source [] (.obj .currentAttack) (.addPower (.const bonus)) .thisChainLink
  let guarded ← if hit then some powered
    else runActions defending [⟨.player opponent, .defendCard wall⟩]
  let damaged ← combatDamage guarded
  let resolved ← if hit then do
      let [trigger] ← some damaged.pendingTriggers | none
      let stacked ← runActions damaged
        ([⟨.player payer, .pickTriggerStart payer⟩, ⟨.player payer, .pickTrigger trigger.id⟩] ++ passBoth)
      if let some (first, last) := eligible then
        let choices := legalActions stacked
        if choices.contains ⟨.player payer, .pickShuffleCard (some first)⟩ &&
            choices.contains ⟨.player payer, .pickShuffleCard none⟩ &&
            !choices.contains ⟨.player payer, .pickShuffleCard (some ownSoul)⟩ &&
            !choices.contains ⟨.player opponent, .pickShuffleCard (some last)⟩ then
          let selection := [⟨.player payer, .pickShuffleCard (some last)⟩].take (if choose then 1 else 0)
          runActions stacked (selection ++ [⟨.player payer, .pickShuffleCard none⟩])
        else none
      else some stacked
    else some damaged
  let remainingSoul := eligible.toList.flatMap fun (first, last) =>
    if hit && choose then [first] else [first, last]
  return (damaged.locate source) == some .combatChain &&
    (resolved.locate source).isNone == hit &&
    (resolved.zone (.player payer .banished)).length == (if hit then 1 else 0) &&
    (resolved.zone (.player payer .soul)) == [ownSoul] &&
    resolved.lifeOf opponent == (if hit then 20 - power - bonus else 20) &&
    resolved.banishedSixPowerThisTurn.contains payer == (hit && decide (6 ≤ power + bonus)) &&
    (resolved.zone (.player opponent .soul)).length == remainingSoul.length &&
    remainingSoul.all (resolved.zone (.player opponent .soul)).contains &&
    (resolved.zone (.player opponent .banished)).length == (if hit && hasSoul && choose then 1 else 0)

#guard [FabCards.MON.MON_206_R, FabCards.MON.MON_207_Y, FabCards.MON.MON_208_B].all fun card =>
  [true, false].all fun hit => [true, false].all fun hasSoul =>
    plunderScenario card hit hasSoul == some true

#guard plunderScenario FabCards.MON.MON_208_B true false 1 == some true
#guard plunderScenario FabCards.MON.MON_207_Y true false (-1) == some true
#guard plunderScenario FabCards.MON.MON_206_R true true 0 false == some true

private def chooseBanish (id : Option ObjId) : Action := ⟨.player payer, .pickShuffleCard id⟩

-- Only the selected face-up attack receives play permission. The bonus depends on the actual recipient.
private def spewScenario (spell : CardDef) (limit : Nat) (light validCost hidden : Bool) : Option Bool := do
  let attack := strike "Test candidate for play permission" 3 (if validCost then limit else limit + 1)
  let hero : CardDef :=
    { id := ⟨"simulation-talent-hero"⟩
      front := { name := "Test defender with talent", types := [.hero], intellect := some 4, life := some 20
                 supertypes := if light then [.talent .light] else [.talent .shadow] } }
  let (withSpell, id) ← placeInHand (table [spell, attack, hero]) payer spell
  let (withTarget, candidate) ← placeCard withSpell payer .banished attack
  let (withDecoy, decoy) ← placeCard withTarget payer .banished attack
  let (ready, _) ← placeCard withDecoy opponent .hero hero
  let obscured := updateSingleObject ready candidate (fun o => { o with faceDown := hidden })
  let prompt ← runActions obscured (play id :: passBoth)
  if !validCost || hidden then
    return !(legalActions prompt).contains (chooseBanish (some candidate)) &&
      !(legalActions prompt).contains (play candidate)
  else
    let armed ← runActions prompt [chooseBanish (some candidate), chooseBanish none]
    let defending ← runActions armed (play candidate :: (passBoth ++ passBoth))
    let link ← defending.combat.bind CombatChain.activeLink?
    let hit ← combatDamage defending
    return !(legalActions prompt).contains (chooseBanish none) &&
      !(legalActions armed).contains (play decoy) &&
      !(legalActions (armed.expireEffects .thisTurn)).contains (play candidate) &&
      (armed.poolOf payer).resources == 3 && (armed.poolOf payer).actionPoints == 1 &&
      (defending.poolOf payer).resources == 3 - limit &&
      linkAttackPower defending link == (if light then 5 else 3) &&
      hit.lifeOf opponent == (if light then 15 else 17)

#guard [(FabCards.MON.MON_212_R, 2), (FabCards.MON.MON_213_Y, 1), (FabCards.MON.MON_214_B, 0)].all
  fun (spell, limit) => [true, false].all fun light => [true, false].all fun validCost =>
    [true, false].all fun hidden => spewScenario spell limit light validCost hidden == some true

-- MON215–MON217 finish all Opt decisions before banishing the new top card.
private def tributeScenario (depth : Nat) (hasDeck : Bool) : Option Bool := do
  let effect := Effect.seqL [.prim (.opt .controller depth), .prim (.banishTopDeck .controller 1 false)]
  let instant : CardDef :=
    { id := ⟨"simulation-opt-into-banishment"⟩
      front := { name := "Test Opt and banish instant", types := [.instant], cost := some {}
                 playEffect := some { body := effect } } }
  let filler := strike "Test unchosen Opt card" 1 0
  let marker := strike "Test Opt card to banish" 6 0
  let (holding, id) ← placeInHand (table [instant, filler, marker]) payer instant
  let (ready, expected) ← if hasDeck then do
    let (bottom, _) ← placeCard holding payer .deck filler
    let (deeper, _) ← placeCard bottom payer .deck filler
    let (withMarker, selected) ← placeCard deeper payer .deck marker
    let (withTop, _) ← placeCard withMarker payer .deck filler
    some (withTop, some selected)
    else some (holding, none)
  let opened ← runActions ready (play id :: passBoth)
  let putBottom : Action := ⟨.player payer, .optPick false none⟩
  let keepTop : Action := ⟨.player payer, .optPick true none⟩
  let moves := if !hasDeck then [] else if depth == 3 then [putBottom, keepTop, putBottom]
    else if depth == 2 then [putBottom, keepTop] else [putBottom]
  let beforeLast ← runActions opened moves.dropLast
  let (resolved, events) ← match moves.getLast? with
    | some last => (step 64 beforeLast last).toOption
    | none => some (opened, [])
  let banished := resolved.zone (.player payer .banished)
  let moved := events.filterMap fun
    | .moved old _ (.player owner .deck) (.player target .banished) =>
      if owner == payer && target == payer then some old else none
    | _ => none
  return (beforeLast.zone (.player payer .banished)).isEmpty &&
    moved == expected.toList &&
    banished.length == (if hasDeck then 1 else 0) &&
    banished.all (fun card => (resolved.cardDefOf? card).any (·.id == marker.id)) &&
    (resolved.zone (.player payer .deck)).length == (if hasDeck then 3 else 0) &&
    (resolved.poolOf payer).actionPoints == 1 && (resolved.poolOf payer).resources == 5

#guard [3, 2, 1].all fun depth => [true, false].all fun deck =>
  tributeScenario depth deck == some true


-- MON218 offers one own graveyard move at resolution and separate optional
-- moves from the Light defending hero's soul per successful attack.
private def existenceScenario (light ahead takeOwn takeOpponent : Bool) : Option Bool := do
  let spell := FabCards.MON.MON_218_B
  let hero : CardDef :=
    { id := ⟨"simulation-soul-target-hero"⟩
      front := { name := "Test opposing hero", types := [.hero], life := some 20, intellect := some 4
                 supertypes := if light then [.talent .light] else [] } }
  let attack := strike "Test two soul-triggering attacks" 2 0
  let base := ((table [spell, hero, attack]).setLife payer (if ahead then 21 else 20)).setPool payer
    { resources := 5, actionPoints := 2 }
  let (withHero, _) ← placeCard base opponent .hero hero
  let (withOwnTarget, own) ← placeCard withHero payer .graveyard attack
  let (withReserve, reserve) ← placeCard withOwnTarget opponent .graveyard attack
  let (withSoul, _) ← placeCard withReserve opponent .soul attack
  let (withMoreSoul, _) ← placeCard withSoul opponent .soul attack
  let (withHeldSpell, marker) ← placeInHand withMoreSoul payer spell
  let (withFirstAttack, first) ← placeInHand withHeldSpell payer attack
  let (ready, second) ← placeInHand withFirstAttack payer attack
  let offered ← runActions ready (play marker :: passBoth)
  let ownAllowed := light && ahead
  let prepared ← if ownAllowed then
      runActions offered (if takeOwn then [chooseBanish (some own), chooseBanish none] else [chooseBanish none])
    else some offered
  let strikeOnce (state : GameState) (id : ObjId) : Option GameState := do
    let defending ← runActions state (play id :: (passBoth ++ passBoth))
    let damaged ← combatDamage defending
    let withTrigger ← if light then do
      let waiting ← resolveSingleTrigger damaged
      let selected ← (waiting.zone (.player opponent .soul)).head?
      runActions waiting (if takeOpponent then [chooseBanish (some selected), chooseBanish none]
        else [chooseBanish none])
      else some damaged
    runActions withTrigger passBoth
  let one ← strikeOnce prepared first
  let two ← strikeOnce one second
  let moved := light && takeOpponent
  return (legalActions offered).contains (chooseBanish (some own)) == ownAllowed &&
    (prepared.locate own).isNone == (ownAllowed && takeOwn) &&
    (two.locate reserve) == some (.player opponent .graveyard) &&
    (two.zone (.player opponent .soul)).length == (if moved then 0 else 2) &&
    (two.zone (.player opponent .banished)).length == (if moved then 2 else 0) &&
    two.lifeOf opponent == (if moved then 14 else 16)

#guard [true, false].all fun light => [true, false].all fun ahead =>
  [true, false].all fun takeOwn => [true, false].all fun takeOpponent =>
    existenceScenario light ahead takeOwn takeOpponent == some true


private def allyAttack (id : ObjId) : Action := ⟨.player payer, .activateAbility id 0⟩

-- MON219–MON220 share an ally attack lifecycle. They differ in the optional
-- hand/soul moves and the condition that grants Go Again.
private def allyScenario (usesPayment hasSoul takePayment takeSoul : Bool) : Option Bool := do
  let token := if usesPayment then FabCards.MON.MON_219 else FabCards.MON.MON_220
  let offering := strike "Test Shadow ally payment" 3 0
  let payment := { offering with front := { offering.front with supertypes := [.talent .shadow] } }
  let ordinary := strike "Test generic ally payment" 3 0
  let ready := (table [token, payment, ordinary]).setPool payer { actionPoints := 2, resources := 5 }
  let spawned := (execPrim ready payer ⟨0⟩ [] (.createToken .controller token.id 1)).1
  -- Initialize the fixture’s fresh ally from its printed life.
  let created := resetAlliesLife spawned
  let [ally] ← some (created.zone (.player payer .permanent)) | none
  let (holding, selected) ← placeInHand created payer payment
  let (withOrdinary, ineligible) ← placeInHand holding payer ordinary
  let (withOwnSoul, ourSoul) ← placeCard withOrdinary payer .soul ordinary
  let armed ← if hasSoul then (placeCard withOwnSoul opponent .soul ordinary).map Prod.fst else some withOwnSoul
  let attacking ← runActions armed (allyAttack ally :: passBoth)
  let link ← attacking.combat.bind CombatChain.activeLink?
  let (moved, rejectedOrdinary) ← if usesPayment then do
      let asked ← resolveSingleTrigger attacking
      let rejected := !(legalActions asked).contains (chooseBanish (some ineligible))
      let paid ← runActions asked (if takePayment then [chooseBanish (some selected), chooseBanish none]
        else [chooseBanish none])
      let result ← if takePayment && hasSoul then do
        let soul ← (paid.zone (.player opponent .soul)).head?
        runActions paid (if takeSoul then [chooseBanish (some soul), chooseBanish none] else [chooseBanish none])
        else some paid
      some (result, rejected)
    else some (attacking, true)
  let defending ← runActions moved passBoth
  let combat ← combatDamage defending
  let resolved ← runActions combat passBoth
  let closed ← runActions resolved passBoth
  let (injured, _) := damageAttackTarget closed (.ally ally) 2
  let (destroyed, _) := damageAttackTarget closed (.ally ally) 6
  let healed := resetAlliesLife injured
  let (cleanup, _) ← microStep { closed with pending := [.endTurnCleanup payer] }
  let funded := cleanup.setPool payer { actionPoints := 1 }
  let nextTurn := { funded with
    phase := .actionPhase, pending := [.priority payer 0], turn := cleanup.turn + 2 }
  let tookSoul := usesPayment && takePayment && hasSoul && takeSoul
  return link.attackSource == some ally && (moved.locate selected).isNone == (usesPayment && takePayment) &&
    rejectedOrdinary && (moved.zone (.player payer .soul)) == [ourSoul] &&
    (moved.zone (.player opponent .banished)).length == (if tookSoul then 1 else 0) &&
    (moved.zone (.player opponent .soul)).length == (if hasSoul && !tookSoul then 1 else 0) &&
    combat.lifeOf opponent == 14 && (closed.poolOf payer).resources == 5 &&
    (closed.poolOf payer).actionPoints == (if !usesPayment && hasSoul then 2 else 1) &&
    !(legalActions closed).contains (allyAttack ally) && (legalActions nextTurn).contains (allyAttack ally) &&
    !(legalActions { armed with active := some opponent }).contains (allyAttack ally) &&
    (injured.obj? ally).bind (·.life) == some 4 && (healed.obj? ally).bind (·.life) == some 6 &&
    (destroyed.zone (.player payer .permanent)).isEmpty

#guard [true, false].all fun payment => [true, false].all fun hasSoul =>
  [true, false].all fun takePayment => [true, false].all fun takeSoul =>
    allyScenario payment hasSoul takePayment takeSoul == some true

end FabTest.MonShadowSoulSimulations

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

-- MON212–MON214 grant temporary permission to one face-up banished attack
-- that meets the printed cost limit. Only a Light defender supplies the bonus.
private def spewScenario (limit : Nat) (light validCost hidden : Bool) : Option Bool := do
  let spell : CardDef :=
    { id := ⟨"simulation-banished-attack-permission"⟩
      front := { name := "Test banished attack permission action", types := [.action],
                 keywords := [.goAgain], defense := some 2
                 cost := some { actionPoints := 1, resources := 2 } } }
  let attack := strike "Test candidate for play permission" 3 (if validCost then limit else limit + 1)
  let hero : CardDef :=
    { id := ⟨"simulation-talent-hero"⟩
      front := { name := "Test defender with talent", types := [.hero], intellect := some 4, life := some 20
                 supertypes := if light then [.talent .light] else [.talent .shadow] } }
  let (withSpell, id) ← placeInHand (table [spell, attack, hero]) payer spell
  let (withTarget, candidate) ← placeCard withSpell payer .banished attack
  let (withDecoy, decoy) ← placeCard withTarget payer .banished attack
  let (ready, defender) ← placeCard withDecoy opponent .hero hero
  let obscured := updateSingleObject ready candidate (fun o => { o with faceDown := hidden })
  let resolved ← runActions obscured (play id :: passBoth)
  let filter := { CardFilter.attackAction with maxCost := some limit }
  let qualifies := (resolved.obj? candidate).any (fun o => !o.faceDown) &&
    (resolved.objectFace? candidate).any (cardFaceMatches filter)
  let permission : ContinuousEffect :=
    { id := resolved.nextTimestamp, source := candidate, controller := payer, target := .obj candidate
      op := .allowBanishedPlay none, duration := .thisTurn, timestamp := ⟨resolved.nextTimestamp⟩ }
  let armed := if qualifies then { resolved with activeEffects := permission :: resolved.activeEffects } else resolved
  let eligible := (legalActions armed).contains (play candidate)
  if !eligible then
    return !validCost || hidden
  else
    let attacking ← runActions armed (play candidate :: passBoth)
    let link ← attacking.combat.bind CombatChain.activeLink?
    let source ← link.attack
    let attacksLight := link.defender == opponent &&
      (attacking.characteristics defender).any (·.supertypes.contains (.talent .light))
    let boosted := if attacksLight then
        applyChainLinkMod attacking payer source [] (.obj .currentAttack) (.addPower (.const 2)) .thisChainLink
      else attacking
    let defending ← runActions boosted passBoth
    let live ← defending.combat.bind CombatChain.activeLink?
    let hit ← combatDamage defending
    return !hidden && validCost && !(legalActions resolved).contains (play candidate) &&
      !(legalActions armed).contains (play decoy) &&
      !(legalActions (armed.expireEffects .thisTurn)).contains (play candidate) &&
      (resolved.poolOf payer).resources == 3 && (resolved.poolOf payer).actionPoints == 1 &&
      (defending.poolOf payer).resources == 3 - limit && attacksLight == light &&
      linkAttackPower defending live == (if light then 5 else 3) &&
      hit.lifeOf opponent == (if light then 15 else 17)

#guard [2, 1, 0].all fun limit =>
  [true, false].all fun light => [true, false].all fun validCost => [true, false].all fun hidden =>
    spewScenario limit light validCost hidden == some true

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


private def runEffect (state : GameState) (source : ObjId) (effects : List Effect) : Option GameState :=
  ((advance 64 { state with pending := .run payer source false [] effects :: state.pending } []).toOption).map Prod.fst

private def isLightHero (state : GameState) (player : PlayerId) : Bool :=
  (state.zone (.player player .hero)).any fun id =>
    (state.characteristics id).any (·.supertypes.contains (.talent .light))

-- MON218 offers one own graveyard move at resolution and separate optional
-- moves from the Light defending hero's soul per successful attack.
private def existenceScenario (light ahead takeOwn takeOpponent : Bool) : Option Bool := do
  let spell : CardDef :=
    { id := ⟨"simulation-light-hero-soul-interrupt"⟩
      front := { name := "Test light hero instant", types := [.instant], cost := some {} } }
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
  let announced ← runActions ready [play marker]
  let [layer] ← some (announced.zone .stack) | none
  let [ownCandidate] ← some ((announced.zone (.player payer .graveyard)).filter fun id =>
    (announced.characteristics id).any (·.types.contains .action)) | none
  let ownAllowed := isLightHero announced opponent && announced.lifeOf payer > announced.lifeOf opponent
  let trigger := Effect.may (.prim (.banish (.declared ownCandidate) false)) .nop
  let offered ← if ownAllowed then runEffect announced layer [trigger] else some announced
  let paying ← if ownAllowed then runActions offered [⟨.player payer, .pickMay takeOwn⟩] else some offered
  let prepared ← runActions paying passBoth
  let strikeOnce (state : GameState) (id : ObjId) : Option GameState := do
    let defending ← runActions state (play id :: (passBoth ++ passBoth))
    let damaged ← combatDamage defending
    let link ← damaged.combat.bind CombatChain.activeLink?
    let source ← link.attack
    let targets := damaged.zone (.player link.defender .soul)
    let withTrigger ← if link.hit && isLightHero damaged link.defender && !targets.isEmpty then do
      let selected ← targets.head?
      let move := Effect.prim (.banish (.declared selected) false)
      let loss := Effect.prim (.loseLife (.seated link.defender) (.const 1))
      let waiting ← runEffect damaged source [.may move loss]
      runActions waiting [⟨.player payer, .pickMay takeOpponent⟩]
      else some damaged
    runActions withTrigger passBoth
  let one ← strikeOnce prepared first
  let two ← strikeOnce one second
  let moved := light && takeOpponent
  return ownAllowed == (light && ahead) && ownCandidate == own &&
    (prepared.locate own).isNone == (ownAllowed && takeOwn) &&
    (two.locate reserve) == some (.player opponent .graveyard) &&
    (two.zone (.player opponent .soul)).length == (if moved then 0 else 2) &&
    (two.zone (.player opponent .banished)).length == (if moved then 2 else 0) &&
    two.lifeOf opponent == (if moved then 14 else 16)

#guard [true, false].all fun light => [true, false].all fun ahead =>
  [true, false].all fun takeOwn => [true, false].all fun takeOpponent =>
    existenceScenario light ahead takeOwn takeOpponent == some true


private def startAllyAttack (state : GameState) (ally : ObjId) : Option GameState := do
  let chainReady := state.combat.all (·.step == .resolution)
  if !canAttackWithAlly state payer ally || !state.canTakeAction payer || !chainReady ||
      state.activatedThisTurn.contains (ally, 0) then none else
    let paid ← spendAssetCost state payer { actionPoints := 1 }
    let proxy : Object :=
      { kind := .attackProxy ally (some (captureLki paid ally payer)), owner := payer, controller := payer
        timestamp := ⟨paid.nextTimestamp⟩ }
    let (stacked, source) ← addObject paid .stack proxy .top
    let pending := Frame.combatStep .attack source :: stacked.pending
    let declared := { stacked with pending, activatedThisTurn := (ally, 0) :: stacked.activatedThisTurn }
    ((advance 64 declared []).toOption).map Prod.fst

-- MON219–MON220 share an ally attack lifecycle. They differ in the optional
-- hand/soul moves and the condition that grants Go Again.
private def allyScenario (usesPayment hasSoul takePayment takeSoul : Bool) : Option Bool := do
  let token : CardDef :=
    { id := ⟨"simulation-shadow-demon-ally"⟩
      front := { name := "Test Shadow demon ally", types := [.token], subtypes := [.ally, .demon]
                 supertypes := [.talent .shadow], life := some 6, power := some 6 } }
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
  let attacking ← startAllyAttack armed ally
  let link ← attacking.combat.bind CombatChain.activeLink?
  let source ← link.attack
  let targets := (attacking.zone (.player payer .hand)).filter fun card =>
    (attacking.characteristics card).any (·.supertypes.contains (.talent .shadow))
  let [chosen] ← some targets | none
  let mayPay := Effect.may (.prim (.banish (.declared chosen) false)) .nop
  let withPayment ← if usesPayment then do
      let asked ← runEffect attacking source [mayPay]
      runActions asked [⟨.player payer, .pickMay takePayment⟩]
    else some attacking
  let paid := (withPayment.locate chosen).isNone
  let moved ← if paid && !((withPayment.zone (.player link.defender .soul)).isEmpty) then do
      let id ← (withPayment.zone (.player link.defender .soul)).head?
      let offered ← runEffect withPayment source [.may (.prim (.banish (.declared id) false)) .nop]
      runActions offered [⟨.player payer, .pickMay takeSoul⟩]
    else some withPayment
  let continued := !usesPayment && !((moved.zone (.player link.defender .soul)).isEmpty)
  let adjusted := if continued then
      applyChainLinkMod moved payer source [] (.obj .currentAttack) (.grantKeyword .goAgain) .thisChainLink
    else moved
  let defending ← runActions adjusted passBoth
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
  return link.attackSource == some ally && paid == (usesPayment && takePayment) &&
    chosen == selected && !(targets.contains ineligible) && (moved.zone (.player payer .soul)) == [ourSoul] &&
    (moved.zone (.player opponent .banished)).length == (if tookSoul then 1 else 0) &&
    (moved.zone (.player opponent .soul)).length == (if hasSoul && !tookSoul then 1 else 0) &&
    combat.lifeOf opponent == 14 && (closed.poolOf payer).resources == 5 &&
    (closed.poolOf payer).actionPoints == (if !usesPayment && hasSoul then 2 else 1) &&
    (startAllyAttack closed ally).isNone && (startAllyAttack nextTurn ally).isSome &&
    (startAllyAttack { armed with active := some opponent } ally).isNone &&
    (injured.obj? ally).bind (·.life) == some 4 && (healed.obj? ally).bind (·.life) == some 6 &&
    (destroyed.zone (.player payer .permanent)).isEmpty

#guard [true, false].all fun payment => [true, false].all fun hasSoul =>
  [true, false].all fun takePayment => [true, false].all fun takeSoul =>
    allyScenario payment hasSoul takePayment takeSoul == some true

end FabTest.MonShadowSoulSimulations

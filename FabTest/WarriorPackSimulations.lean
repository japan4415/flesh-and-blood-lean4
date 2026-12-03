module

import FabCards.MPW
import FabCards.CRU
import FabTest.CruSimulationFixtures
meta import FabCards.MPW
meta import FabCards.CRU
meta import FabTest.CruSimulationFixtures

namespace FabTest.WarriorPackSimulations

open Fab FabTest.CruSimulationFixtures

private def sword := FabCards.WTR.WTR_115
private def attackCard := FabCards.CRU.CRU_192_R

private def arena (cards : List CardDef) : GameState :=
  let start : GameState :=
    { config := .ccDuel, cards := ⟨cards⟩, turn := 3, active := some payer
      turnOrder := [payer, opponent], phase := .actionPhase, pending := [.priority payer 0] }
  ((start.setLife payer 20).setLife opponent 20).setPool payer { resources := 6, actionPoints := 2 }

private def resolveTrigger (s : GameState) : Option GameState := do
  let [trigger] ← some s.pendingTriggers | none
  runActions s [⟨.player payer, .pickTriggerStart payer⟩, ⟨.player payer, .pickTrigger trigger.id⟩]

private def attack (s : GameState) (withWeapon : Bool) : Option GameState := do
  let card := if withWeapon then sword else attackCard
  let (ready, id) ← placeCard s payer (if withWeapon then .weapon else .hand) card
  let announce := if withWeapon then ActionKind.attackWeapon id else .playCard id
  runActions ready (⟨.player payer, announce⟩ :: passBoth)

private def steelOnSteel (reaction : CardDef) (withWeapon : Bool) : Option Bool := do
  let (ready, id) ← placeInHand (arena [sword, attackCard, reaction]) opponent reaction
  let entered ← attack ready withWeapon
  let defending ← runActions entered (passBoth ++ [⟨.player opponent, .defendDone⟩] ++ passBoth)
  let resolved ← runActions defending [⟨.player payer, .pass⟩, ⟨.player opponent, .playCard id⟩,
    ⟨.player opponent, .pass⟩, ⟨.player payer, .pass⟩]
  let link ← resolved.combat.bind CombatChain.activeLink?
  let [defender] ← some link.defending | none
  let expected := reaction.front.defense.getD 0 + if withWeapon then 1 else 0
  return objEffectiveDefense resolved defender == some expected && linkTotalDefense resolved link == expected.toNat

#guard [FabCards.MPW.MPW_096_R, FabCards.MPW.MPW_097_Y, FabCards.MPW.MPW_098_B].all fun card =>
  steelOnSteel card true == some true && steelOnSteel card false == some true

private def heavySwing : Option Bool := do
  let aura := FabCards.MPW.MPW_133_R
  let (ready, id) ← placeInHand (arena [sword, aura]) payer aura
  let installed ← runActions ready (⟨.player payer, .playCard id⟩ :: passBoth)
  let [permanent] ← some (installed.zone (.player payer .permanent)) | none
  let nextTurn := { installed with
    turn := 5
    pending := [.startPhaseWork payer, .actionPhaseStart payer] }
  let (phase, _) ← (advance 64 nextTurn []).toOption
  let triggered ← resolveTrigger phase
  let entered ← attack triggered true
  let link ← entered.combat.bind CombatChain.activeLink?
  return (triggered.obj? permanent).isNone && linkAttackPower entered link == 6

#guard heavySwing == some true

private def bladeDance (withWeapon : Bool) : Option Bool := do
  let token := FabCards.MPW.MPW_134
  let start := arena [sword, attackCard, token]
  let installed := createTokens start payer token.id 1
  let [original] ← some (installed.zone (.player payer .permanent)) | none
  let card := if withWeapon then sword else attackCard
  let (ready, id) ← placeCard installed payer (if withWeapon then .weapon else .hand) card
  let announce := if withWeapon then ActionKind.attackWeapon id else .playCard id
  let paid ← runActions ready [⟨.player payer, announce⟩]
  if !withWeapon then return paid.pendingTriggers.isEmpty && (paid.obj? original).isSome
  else
    let stacked ← resolveTrigger paid
    let entered ← runActions stacked (passBoth ++ passBoth)
    let link ← entered.combat.bind CombatChain.activeLink?
    return (entered.obj? original).isNone && linkHasKeyword entered link .goAgain

#guard bladeDance true == some true
#guard bladeDance false == some true

private def flurryLimit : Option Bool := do
  let token := FabCards.MPW.MPW_135
  let start := (arena [sword, attackCard, token]).setPool payer { resources := 6, actionPoints := 3 }
  let installed := createTokens start payer token.id 2
  let (withSword, id) ← placeCard installed payer .weapon sword
  let (ready, block) ← placeInHand withSword opponent attackCard
  let announce : Action := ⟨.player payer, .attackWeapon id⟩
  let queued ← runActions ready [announce]
  let [first, second] ← some queued.pendingTriggers | none
  let choices : List Action := [⟨.player payer, .pickTriggerStart payer⟩,
    ⟨.player payer, .pickTrigger first.id⟩, ⟨.player payer, .pickTrigger second.id⟩]
  let entered ← runActions queued (choices ++ passBoth ++ passBoth ++ passBoth)
  let defend : Action := ⟨.player opponent, .defendDone⟩
  let throughDamage := passBoth ++ passBoth ++ passBoth
  let firstLink ← runActions entered (passBoth ++ [defend] ++ throughDamage)
  let secondIsLegal := (legalActions firstLink).contains announce
  let next ← runActions firstLink (announce :: (passBoth ++ passBoth))
  let secondLink ← runActions next (⟨.player opponent, .defendCard block⟩ :: defend :: throughDamage)
  return secondIsLegal && !(legalActions secondLink).contains announce &&
    (entered.zone (.player payer .permanent)).isEmpty && secondLink.combat.any (·.step == .resolution) &&
    (secondLink.poolOf payer).actionPoints == 1 && secondLink.activatedThisTurn.count (id, 0) == 2

#guard flurryLimit == some true

private def createWarriorAura (equip : Bool) (mode : Nat) : Option Bool := do
  let shuck := FabCards.MPW.MPW_129_B
  let leggings := FabCards.MPW.MPW_016
  let dance := FabCards.MPW.MPW_134
  let flurry := FabCards.MPW.MPW_135
  let initial := arena [shuck, leggings, dance, flurry]
  let created ← if equip then do
      let (ready, id) ← placeCard initial payer .legs leggings
      let chosen ← runActions ready (⟨.player payer, .activateAbility id 0 none⟩ :: passBoth)
      runActions chosen [⟨.player payer, .pickMode mode⟩]
    else do
      let (ready, id) ← placeInHand initial payer shuck
      runActions ready (⟨.player payer, .playCard id⟩ :: passBoth)
  let [token] ← some (created.zone (.player payer .permanent)) | none
  let expected := if equip && mode == 0 then dance else flurry
  return (created.cardDefOf? token).any (·.id == expected.id) &&
    (created.zone (.player payer .legs)).isEmpty

#guard createWarriorAura false 0 == some true
#guard createWarriorAura true 0 == some true
#guard createWarriorAura true 1 == some true

private def steelToTheDome (warrior : Bool) : Option Bool := do
  let action := FabCards.MPW.MPW_070_R
  let hero := if warrior then FabCards.WTR.WTR_113 else FabCards.WTR.WTR_001
  let (withHero, _) ← placeCard (arena [action, sword, hero, attackCard]) opponent .hero hero
  let (withCard, keep) ← placeInHand withHero opponent attackCard
  let (withTwo, selected) ← placeInHand withCard opponent attackCard
  let (ready, boost) ← placeInHand withTwo payer action
  let strengthened ← runActions ready (⟨.player payer, .playCard boost⟩ :: passBoth)
  let entered ← attack strengthened true
  let link ← entered.combat.bind CombatChain.activeLink?
  let damaged ← runActions entered (passBoth ++ [⟨.player opponent, .defendDone⟩] ++ passBoth ++ passBoth)
  if !warrior then
    return linkAttackPower entered link == 7 && damaged.lifeOf opponent == 13 && damaged.pendingTriggers.isEmpty
  else
    let stacked ← resolveTrigger damaged
    let waiting ← runActions stacked passBoth
    let discarded ← runActions waiting [⟨.player opponent, .pickDiscardCard selected⟩]
    return linkAttackPower entered link == 7 && discarded.lifeOf opponent == 13 &&
      discarded.zone (.player opponent .hand) == [keep] && (discarded.zone (.player opponent .graveyard)).length == 1

#guard steelToTheDome true == some true
#guard steelToTheDome false == some true

private def saber : CardDef :=
  FabCards.WTR.draftCard FabCards.CRU.Meta.CRU_079_meta [FabCards.WTR.weaponAttackAbility 1]

private def swordCounter (state : GameState) (id : ObjId) : Nat :=
  ((state.obj? id).map (·.counterCount .plusOnePower)).getD 0

private def resolveSharpen
    (start : GameState) (card : CardDef) (weapon : ObjId) : Option GameState := do
  let (ready, source) ← placeInHand start payer card
  runActions ready ([⟨.player payer, .playCard source⟩, ⟨.player payer, .pickWeaponTarget weapon⟩] ++ passBoth)

private def tokenThreshold (card token : CardDef) (initial : Nat) (createsToken : Bool) : Option Bool := do
  let (placed, weapon) ← placeCard (arena [card, saber, token]) payer .weapon saber
  let ready := if initial == 0 then placed else
    updateSingleObject placed weapon (·.addCounterVal .plusOnePower initial)
  let resolved ← resolveSharpen ready card weapon
  let permanents := resolved.zone (.player payer .permanent)
  return swordCounter resolved weapon == initial + 1 &&
    (permanents.filter (fun id => (resolved.cardDefOf? id).any (·.id == token.id))).length ==
      (if createsToken then 1 else 0) && (resolved.poolOf payer).actionPoints == 2

#guard tokenThreshold FabCards.MPW.MPW_103_R FabCards.MPW.MPW_135 0 true == some true
#guard tokenThreshold FabCards.MPW.MPW_104_Y FabCards.MPW.MPW_135 0 false == some true
#guard tokenThreshold FabCards.MPW.MPW_104_Y FabCards.MPW.MPW_135 1 true == some true
#guard tokenThreshold FabCards.MPW.MPW_105_B FabCards.MPW.MPW_135 1 false == some true
#guard tokenThreshold FabCards.MPW.MPW_105_B FabCards.MPW.MPW_135 2 true == some true

#guard [ (FabCards.MPW.MPW_123_R, 0), (FabCards.MPW.MPW_124_Y, 1), (FabCards.MPW.MPW_125_B, 2) ].all
  fun (card, initial) => tokenThreshold card FabCards.MPW.MPW_134 initial true == some true

#guard tokenThreshold FabCards.MPW.MPW_124_Y FabCards.MPW.MPW_134 0 false == some true
#guard tokenThreshold FabCards.MPW.MPW_125_B FabCards.MPW.MPW_134 1 false == some true

private def sharpenAtEnd (removesAll : Bool) : Option Bool := do
  let incline := FabCards.MPW.MPW_120_Y
  let (withSword, selected) ← placeCard (arena [incline, saber]) payer .weapon saber
  let (withTwo, other) ← placeCard withSword payer .weapon saber
  let ready := [selected, other].foldl (fun state id =>
    updateSingleObject state id (·.addCounterVal .plusOnePower 2)) withTwo
  let resolved ← if removesAll then do
      let first ← resolveSharpen ready incline selected
      resolveSharpen first incline selected
    else pure ready
  if !removesAll then return (beginEndPhase resolved payer []).pendingTriggers.isEmpty
  let atEnd := beginEndPhase resolved payer []
  let (ordered, _) ← (advance 64 atEnd []).toOption
  let [first, second] ← some ordered.pendingTriggers | none
  let cleaned ← runActions ordered ([⟨.player payer, .pickTriggerStart payer⟩,
    ⟨.player payer, .pickTrigger first.id⟩, ⟨.player payer, .pickTrigger second.id⟩])
  return swordCounter resolved selected == 4 && swordCounter cleaned selected == 0 &&
    swordCounter cleaned other == 2 && cleaned.delayedTriggers.isEmpty

#guard sharpenAtEnd true == some true
#guard sharpenAtEnd false == some true

private def inclineCost (card : CardDef) (initial : Nat) (discounted : Bool) : Option Bool := do
  let (withFirst, selected) ← placeCard (arena [card, saber]) payer .weapon saber
  let (withSecond, other) ← placeCard withFirst payer .weapon saber
  let ready := if initial == 0 then withSecond else
    updateSingleObject withSecond selected (·.addCounterVal .plusOnePower initial)
  let resolved ← resolveSharpen ready card selected
  let (paidOther, _) ← (step 64 resolved ⟨.player payer, .attackWeapon other⟩).toOption
  let (paidSelected, _) ← (step 64 resolved ⟨.player payer, .attackWeapon selected⟩).toOption
  let entered ← runActions paidSelected passBoth
  let link ← entered.combat.bind CombatChain.activeLink?
  let cost := if discounted then 0 else 1
  let keepsDiscount (state : GameState) :=
    state.activeEffects.any (fun effect => effect.target == .nextWeaponAttack selected)
  return (paidOther.poolOf payer).resources == 5 &&
    keepsDiscount paidOther == discounted && !keepsDiscount paidSelected &&
    (paidSelected.poolOf payer).resources == 6 - cost && linkAttackPower entered link == initial + 3

#guard inclineCost FabCards.MPW.MPW_119_R 0 true == some true
#guard inclineCost FabCards.MPW.MPW_120_Y 0 false == some true
#guard inclineCost FabCards.MPW.MPW_120_Y 1 true == some true
#guard inclineCost FabCards.MPW.MPW_121_B 1 false == some true
#guard inclineCost FabCards.MPW.MPW_121_B 2 true == some true

private def unavailableSword (removeAfterDeclaration : Bool) : Option Bool := do
  let edict := FabCards.MPW.MPW_103_R
  let flurry := FabCards.MPW.MPW_135
  let hammer := FabCards.WTR.WTR_040
  let (withEnemy, enemy) ← placeCard (arena [edict, flurry, saber, hammer]) opponent .weapon saber
  let (withHammer, _) ← placeCard withEnemy payer .weapon hammer
  let (ready, action) ← placeInHand withHammer payer edict
  let play : Action := ⟨.player payer, .playCard action⟩
  if !removeAfterDeclaration then return !(legalActions ready).contains play && swordCounter ready enemy == 0
  let (withSword, selected) ← placeCard ready payer .weapon saber
  let staged ← runActions withSword [play]
  let choices := legalActions staged
  let declared ← runActions staged [⟨.player payer, .pickWeaponTarget selected⟩]
  let (removed, moved) ← moveObj declared selected (.player payer .graveyard) .top false
  let resolved ← runActions removed passBoth
  return choices.contains ⟨.player payer, .pickWeaponTarget selected⟩ &&
    !choices.contains ⟨.player payer, .pickWeaponTarget enemy⟩ && swordCounter resolved moved == 0 &&
    resolved.delayedTriggers.isEmpty && (resolved.zone (.player payer .permanent)).isEmpty &&
    (resolved.poolOf payer).actionPoints == 2

#guard unavailableSword false == some true
#guard unavailableSword true == some true

private def jiveCreatesBladeDance : Option Bool := do
  let jive := FabCards.MPW.MPW_115_B
  let dance := FabCards.MPW.MPW_134
  let (ready, source) ← placeInHand (arena [jive, dance]) payer jive
  let resolved ← runActions ready (⟨.player payer, .playCard source⟩ :: passBoth)
  let [token] ← some (resolved.zone (.player payer .permanent)) | none
  return (resolved.cardDefOf? token).any (·.id == dance.id) &&
    (resolved.poolOf payer).actionPoints == 1

#guard jiveCreatesBladeDance == some true

private def overbear (withWeapon : Bool) : Option Bool := do
  let card := FabCards.MPW.MPW_151_R
  let (ready, id) ← placeInHand (arena [card, sword, attackCard]) payer card
  let resolved ← runActions ready (⟨.player payer, .playCard id⟩ :: passBoth)
  let entered ← attack resolved withWeapon
  let link ← entered.combat.bind CombatChain.activeLink?
  return linkHasKeyword entered link .dominate == withWeapon && entered.activeEffects.isEmpty == withWeapon

#guard overbear true == some true
#guard overbear false == some true

private def sharpenBeforeActivation : Option Bool := do
  let plate := FabCards.MPW.MPW_014
  let incline := FabCards.MPW.MPW_121_B
  let (withWeapon, weapon) ← placeCard (arena [plate, incline, saber]) payer .weapon saber
  let (ready, armor) ← placeCard withWeapon payer .chest plate
  let preexisting := updateSingleObject ready weapon (·.addCounterVal .plusOnePower 1)
  let activate : Action := ⟨.player payer, .activateAbility armor 0 none⟩
  let sharpened ← resolveSharpen ready incline weapon
  let (away, _) ← moveObj sharpened weapon (.player payer .graveyard) .top false
  let (nextTurn, _) ← microStep { away with pending := [.endTurnCleanup payer] }
  let paid ← runActions away [activate]
  let finished ← runActions paid passBoth
  return !(legalActions preexisting).contains activate && (legalActions away).contains activate &&
    nextTurn.sharpenedThisTurn.isEmpty && (paid.zone (.player payer .chest)).isEmpty &&
    (paid.poolOf payer).resources == 6 && (finished.poolOf payer).resources == 7

#guard sharpenBeforeActivation == some true

private def reactToWeapon (state : GameState) (weapon : ObjId) (reaction : CardDef) :
    Option (GameState × ObjId) := do
  let (ready, card) ← placeInHand state payer reaction
  let defending ← runActions ready (⟨.player payer, .attackWeapon weapon⟩ :: (passBoth ++ passBoth))
  let reacting ← runActions defending (⟨.player opponent, .defendDone⟩ :: passBoth)
  return (reacting, card)

private def deadlyDisplay (reaction : CardDef) (bonus : Int) (sharpened : Bool) : Option Bool := do
  let incline := FabCards.MPW.MPW_121_B
  let flurry := FabCards.MPW.MPW_135
  let (ready, weapon) ← placeCard (arena [reaction, incline, flurry, saber]) payer .weapon saber
  let prepared ← if sharpened then resolveSharpen ready incline weapon else
    some (updateSingleObject ready weapon (·.addCounterVal .plusOnePower 1))
  let (reacting, card) ← reactToWeapon prepared weapon reaction
  let after ← runActions reacting (⟨.player payer, .playCard card⟩ :: passBoth)
  let link ← after.combat.bind CombatChain.activeLink?
  let damaged ← runActions after passBoth
  let remains := linkAttackPower after link == 3 + bonus && damaged.lifeOf opponent == 17 - bonus
  if !sharpened then return remains && damaged.pendingTriggers.isEmpty
  let stacked ← resolveTrigger damaged
  let created ← runActions stacked passBoth
  return remains && controlledPermanentCount created payer flurry.id == 1

#guard [ (FabCards.MPW.MPW_080_R, 3), (FabCards.MPW.MPW_081_Y, 2), (FabCards.MPW.MPW_082_B, 1) ].all
  fun (reaction, bonus) => [true, false].all (deadlyDisplay reaction bonus · == some true)

private def sparks (weaponCard : CardDef) (expectSuccess : Bool) : Option Bool := do
  let reaction := FabCards.MPW.MPW_026_R
  let (ready, weapon) ← placeCard (arena [reaction, weaponCard]) payer .weapon weaponCard
  let (reacting, card) ← reactToWeapon ready weapon reaction
  let play : Action := ⟨.player payer, .playCard card⟩
  if !expectSuccess then return !(legalActions reacting).contains play
  let enhanced ← runActions reacting (play :: passBoth)
  let link ← enhanced.combat.bind CombatChain.activeLink?
  let damaging ← runActions enhanced passBoth
  let stacked ← resolveTrigger damaging
  let (resolved, events) ← (step 64 (← runActions stacked [⟨.player payer, .pass⟩]) ⟨.player opponent, .pass⟩).toOption
  return linkAttackPower enhanced link == 4 && resolved.lifeOf opponent == 16 &&
    swordCounter resolved weapon == 1 && events.contains (.sharpened payer weapon) &&
    resolved.sharpenedThisTurn == [{ player := payer, target := weapon, wasSword := true }]

#guard sparks saber true == some true
#guard sparks FabCards.WTR.WTR_040 false == some true

private def playSwordmastersPath (s : GameState) (card : CardDef) : Option GameState := do
  let (ready, id) ← placeInHand s payer card
  runActions ready (⟨.player payer, .playCard id⟩ :: passBoth)

private def swordmastersPathPower (card : CardDef) (bonus : Nat) : Option Bool := do
  let resolved ← playSwordmastersPath (arena [card, sword, attackCard]) card
  let unrelated ← attack resolved false
  let unrelatedLink ← unrelated.combat.bind CombatChain.activeLink?
  let swordAttack ← attack resolved true
  let swordLink ← swordAttack.combat.bind CombatChain.activeLink?
  return card.wfBool && (resolved.poolOf payer).actionPoints == 2 &&
    linkAttackPower unrelated unrelatedLink == (attackCard.front.power.getD 0).toNat &&
    linkAttackPower swordAttack swordLink == (sword.front.power.getD 0).toNat + bonus

#guard [(FabCards.MPW.MPW_130_R, 3), (FabCards.MPW.MPW_131_Y, 2), (FabCards.MPW.MPW_132_B, 1)].all
  fun (card, bonus) => swordmastersPathPower card bonus == some true

private def swordmastersPathSharpen (copies : Nat) : Option Bool := do
  let path := FabCards.MPW.MPW_130_R
  let edict := FabCards.MPW.MPW_104_Y
  let flurry := FabCards.MPW.MPW_135
  let axe := { saber with
    id := ⟨"swordmasters-path-fixture-axe"⟩
    front := { saber.front with subtypes := [.axe, .oneHanded] } }
  let (withSword, weapon) ← placeCard (arena [path, edict, flurry, saber, axe]) payer .weapon saber
  let (ready, other) ← placeCard withSword payer .weapon axe
  let installed ← (List.replicate copies path).foldlM playSwordmastersPath ready
  let otherSharpened := (execPrim installed payer other [] (.sharpen .self_)).1
  let resolved ← resolveSharpen otherSharpened edict weapon
  let repeated := (execPrim resolved payer weapon [] (.sharpen .self_)).1
  let (finishedTurn, _) ← microStep { installed with pending := [.endTurnFinish] }
  let expired := (execPrim finishedTurn payer weapon [] (.sharpen .self_)).1
  return swordCounter otherSharpened other == 1 &&
    swordCounter resolved weapon == 1 + copies &&
    controlledPermanentCount resolved payer flurry.id == 1 &&
    resolved.delayedTriggers.length == 2 + copies &&
    resolved.sharpenedThisTurn.countP (·.wasSword) == 1 + copies &&
    swordCounter repeated weapon == 2 + copies && swordCounter expired weapon == 1

#guard [1, 2].all fun copies => swordmastersPathSharpen copies == some true

end FabTest.WarriorPackSimulations

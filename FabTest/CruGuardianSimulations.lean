module

import FabTest.CruSimulationFixtures
meta import FabTest.CruSimulationFixtures

/-! # Crucible of War Guardian rule simulations -/

namespace FabTest.CruGuardianSimulations

open Fab FabTest.CruSimulationFixtures

-- CRU024 motivates distinguishing a repeatable weapon activation from a once-per-turn one
-- (CR 5.2.2, 8.3.1).
private def repeatWeaponAttack (oncePerTurn : Bool) : Option Bool := do
  let hammer : CardDef :=
    { id := ⟨"simulation-repeat-weapon"⟩
      front := { name := "Test hammer", types := [.weapon], subtypes := [.hammer, .twoHanded]
                 power := some 6
                 abilities := [.activated .action oncePerTurn { actionPoints := 1, resources := 4 }
                   [] none false { body := .prim .weaponAttack }] } }
  let initial : GameState :=
    { config := GameConfig.ccDuel, cards := ⟨[hammer]⟩, turn := 3, active := some payer
      phase := .actionPhase, turnOrder := [payer, opponent], pending := [.priority payer 0] }
  let funded := ((initial.setLife payer 20).setLife opponent 20).setPool payer
    { actionPoints := 2, resources := 8 }
  let (ready, weaponId) ← placeCard funded payer .weapon hammer
  let swing : Action := ⟨.player payer, .attackWeapon weaponId⟩
  let firstHalf := swing :: (passBoth ++ passBoth)
  let finish := ⟨.player opponent, .defendDone⟩ :: (passBoth ++ passBoth ++ passBoth)
  let first ← runActions ready (firstHalf ++ finish)
  let firstLink ← first.combat.bind CombatChain.activeLink?
  let enoughAfterFirst := first.poolOf payer == { actionPoints := 1, resources := 4 }
  let sourcePreserved := firstLink.attackSource == some weaponId
  let firstDamage := first.lifeOf opponent == 14 && firstLink.damageDealt == 6
  if oncePerTurn then
    return firstDamage && sourcePreserved && enoughAfterFirst &&
      !((legalActions first).contains swing) && (runActions first [swing]).isNone
  let second ← runActions first (firstHalf ++ finish)
  let secondLink ← second.combat.bind CombatChain.activeLink?
  return firstDamage && sourcePreserved && enoughAfterFirst &&
    (legalActions first).contains swing && secondLink.attackSource == some weaponId &&
    secondLink.turnAttackOrdinal == 2 && secondLink.damageDealt == 6 &&
    second.lifeOf opponent == 8 && second.turn == ready.turn &&
    second.poolOf payer == { actionPoints := 0, resources := 0 } &&
    !((legalActions second).contains swing)

#guard repeatWeaponAttack false == some true
#guard repeatWeaponAttack true == some true

-- CRU025 motivates combining a paid destruction, a turn-wide keyword filter, and Temper
-- (CR 5.2.2, 6.2, 8.3.5, 8.3.10).
private def crushOnlyBonus : Option Bool := do
  let equipment : CardDef :=
    { id := ⟨"simulation-crush-equipment"⟩
      front := { name := "Test arm equipment", types := [.equipment], subtypes := [.arms]
                 defense := some 2, keywords := [.temper]
                 abilities := [.activated .action false { actionPoints := 1, resources := 3 }
                   [{ cost := .destroySelf }] none true
                   { body := .grant (.allAttacks { keywords := [.crush] })
                       (.addPower (.const 2)) .thisTurn }] } }
  let strike (id : String) (keywords : List KeywordInst) : CardDef :=
    { id := ⟨id⟩
      front := { name := "Test attack", types := [.action], subtypes := [.attack], power := some 5
                 cost := some { actionPoints := 1 }, keywords := keywords } }
  let crush := strike "simulation-crush-attack" [.crush, .goAgain]
  let plain := strike "simulation-non-crush-attack" []
  let initial : GameState :=
    { config := GameConfig.ccDuel, cards := ⟨[equipment, crush, plain]⟩, turn := 3
      active := some payer, phase := .actionPhase, turnOrder := [payer, opponent]
      pending := [.priority payer 0] }
  let funded := ((initial.setLife payer 20).setLife opponent 20).setPool payer
    { actionPoints := 1, resources := 3 }
  let (equipped, equipId) ← placeCard funded payer .arms equipment
  let (onChain, armorId) ← moveObj equipped equipId .combatChain .top false
  let (wornOnce, _) := applyEquipmentWear onChain armorId
  let (defendedAgain, armorAgain) ← moveObj wornOnce armorId .combatChain .top false
  let (wornOut, _) := applyEquipmentWear defendedAgain armorAgain
  let graveyard := Zone.player payer .graveyard
  let destroyed (state : GameState) := (state.zone graveyard).any fun id =>
    (state.cardDefOf? id).any (·.id == equipment.id)
  let paid ← runActions equipped [⟨.player payer, .activateAbility equipId 0 none⟩]
  let buffed ← runActions paid passBoth
  let attackWith (state : GameState) (card : CardDef) : Option (GameState × Nat) := do
    let (ready, id) ← placeInHand state payer card
    let announce : Action := ⟨.player payer, .playCard id⟩
    let defending ← runActions ready (announce :: (passBoth ++ passBoth))
    let finish := ⟨.player opponent, .defendDone⟩ :: (passBoth ++ passBoth ++ passBoth)
    let resolved ← runActions defending finish
    let link ← resolved.combat.bind CombatChain.activeLink?
    return (resolved, link.damageDealt)
  let (first, firstDamage) ← attackWith buffed crush
  let (second, secondDamage) ← attackWith first crush
  let (_, plainDamage) ← attackWith buffed plain
  let (_, expiredDamage) ← attackWith (buffed.expireEffects .thisTurn) crush
  return objEffectiveDefense wornOnce armorId == some 1 && destroyed wornOut &&
    destroyed paid && paid.activeEffects.isEmpty &&
    (paid.poolOf payer).resources == 0 && (paid.poolOf payer).actionPoints == 0 &&
    (buffed.poolOf payer).actionPoints == 1 && first.turn == second.turn &&
    [firstDamage, secondDamage, plainDamage, expiredDamage] == [7, 7, 5, 5]

#guard crushOnlyBonus == some true

-- CRU026 motivates selecting equipment by controller and counter after a Crush threshold
-- has been met (CR 6.6.6, 7.5, 8.3.7).
private def crushEquipmentTargets (state : GameState) (link : ChainLink) : List ObjId :=
  if crushTriggered link then
    ((activationArenaZones state).flatMap state.zone).eraseDups.filter fun id =>
      (state.obj? id).any (fun obj => !obj.faceDown && 0 < obj.counterCount .minusOneDefense) &&
        (state.characteristics id).any fun chars =>
          chars.controller == link.defender && chars.types.contains .equipment
  else []

private def resolveCrushEquipment (state : GameState) (link : ChainLink) (target : ObjId) :
    Option GameState :=
  if (crushEquipmentTargets state link).contains target then
    some (destroyManyObjs state [target]).1
  else none

private def crushEquipmentScenario (blockDefense prevented : Int) : Option Bool := do
  let attacker : CardDef :=
    { id := ⟨"simulation-crush-hero-damage"⟩
      front := { name := "Test crush attack", types := [.action], subtypes := [.attack]
                 keywords := [.crush], power := some 8
                 cost := some { actionPoints := 1, resources := 4 } } }
  let blocker : CardDef :=
    { id := ⟨"simulation-crush-blocker"⟩
      front := { name := "Test defender", types := [.action], defense := some blockDefense } }
  let armor (id : String) (slot : Subtype) : CardDef :=
    { id := ⟨id⟩
      front := { name := "Test equipment", types := [.equipment], subtypes := [slot]
                 defense := some 2 } }
  let worn := armor "simulation-worn-equipment" .head
  let fresh := armor "simulation-fresh-equipment" .chest
  let item : CardDef :=
    { id := ⟨"simulation-marked-item"⟩
      front := { name := "Test item", types := [.action], subtypes := [.item] } }
  let start : GameState :=
    { config := GameConfig.ccDuel, cards := ⟨[attacker, blocker, worn, fresh, item]⟩,
      turn := 3, active := some payer, phase := .actionPhase, turnOrder := [payer, opponent]
      pending := [.priority payer 0] }
  let funded := ((start.setLife payer 20).setLife opponent 20).setPool payer
    { actionPoints := 1, resources := 4 }
  let (withAttack, attackId) ← placeInHand funded payer attacker
  let (holding, blockId) ← placeInHand withAttack opponent blocker
  let (equipped, eligible) ← placeCard holding opponent .head worn
  let (secondArmor, clean) ← placeCard equipped opponent .chest fresh
  let (ownArmor, own) ← placeCard secondArmor payer .head worn
  let (withItem, itemId) ← placeCard ownArmor opponent .permanent item
  let board := [eligible, own, itemId].foldl (fun state id =>
    updateSingleObject state id (·.addCounterVal .minusOneDefense 1)) withItem
  let ready := if prevented > 0 then
    (execPrim board payer attackId []
      (.preventNextDamage .opposingHero (.const prevented) .thisTurn)).1
  else board
  let play : Action := ⟨.player payer, .playCard attackId⟩
  let defending ← runActions ready (play :: (passBoth ++ passBoth))
  let actions : List Action := [⟨.player opponent, .defendCard blockId⟩,
    ⟨.player opponent, .defendDone⟩] ++ passBoth ++ passBoth ++ passBoth
  let damaged ← runActions defending actions
  let link ← damaged.combat.bind CombatChain.activeLink?
  let expectedDamage := (8 - blockDefense - prevented).toNat
  let dealt := link.damageDealt == expectedDamage
  if expectedDamage < 4 then
    return dealt && (crushEquipmentTargets damaged link).isEmpty &&
      (resolveCrushEquipment damaged link eligible).isNone
  let counterless := updateSingleObject damaged eligible (·.clearCounterVal .minusOneDefense)
  let destroyed ← resolveCrushEquipment damaged link eligible
  let graveyard := Zone.player opponent .graveyard
  return dealt && crushEquipmentTargets damaged link == [eligible] &&
    ((destroyed.zone graveyard).any fun id => (destroyed.cardDefOf? id).any (·.id == worn.id)) &&
    destroyed.locate eligible == none && destroyed.locate clean == some (.player opponent .chest) &&
    destroyed.locate own == some (.player payer .head) &&
    (resolveCrushEquipment counterless link eligible).isNone

#guard crushEquipmentScenario 4 0 == some true
#guard crushEquipmentScenario 5 0 == some true
#guard crushEquipmentScenario 4 1 == some true

-- CRU027 motivates validating a single-name selection and reordering the unselected
-- part of a private deck prefix after the Crush threshold (CR 2.7, 3.7, 8.3.7).
private def resolveNamedDeckPrefix (state : GameState) (link : ChainLink)
    (chosen newOrder : List ObjId) : Option GameState := do
  if !crushTriggered link then none else
  let zone := Zone.player link.defender .deck
  let deck := state.zone zone
  let visible := deck.take 5
  if visible.isEmpty then
    if chosen.isEmpty && newOrder.isEmpty then some state else none
  else
    let first ← chosen.head?
    let name ← (state.characteristics first).map (·.name)
    let valid := chosen.eraseDups.length == chosen.length && chosen.all fun id =>
      visible.contains id && (state.characteristics id).any (·.name == name)
    let unselected := visible.filter (fun id => !chosen.contains id)
    if !valid || !newOrder.isPerm unselected then none else
      let (banished, _) := banishManyObjs state link.defender false chosen
      let arranged := newOrder ++ deck.drop 5
      if arranged.isPerm (banished.zone zone) then some (banished.reorder zone arranged) else none

private def sameNameDeckScenario : Option Bool := do
  let entry (id name : String) (pitch : Nat) (color : ColorStrip) : CardDef :=
    { id := ⟨id⟩, front := { name, types := [.action], pitch := some pitch, color := some color } }
  let red := entry "simulation-same-name-first" "Same name" 1 .red
  let blue := entry "simulation-same-name-second" "Same name" 3 .blue
  let other := entry "simulation-different-name" "Different name" 2 .yellow
  let initial : GameState := { config := GameConfig.ccDuel, cards := ⟨[red, blue, other]⟩ }
  let link : ChainLink :=
    { linkId := ⟨1⟩, attacker := payer, defender := opponent, damageDealt := 4
      attackLki := captureLki initial ⟨0⟩ payer }
  let deck := Zone.player opponent .deck
  let (tail, bottom) ← placeCard initial opponent .deck red
  let (withFifth, fifth) ← placeCard tail opponent .deck other
  let (withFourth, fourth) ← placeCard withFifth opponent .deck other
  let (withThird, third) ← placeCard withFourth opponent .deck blue
  let (withSecond, second) ← placeCard withThird opponent .deck other
  let (ready, first) ← placeCard withSecond opponent .deck red
  let result ← resolveNamedDeckPrefix ready link [first, third] [fifth, second, fourth]
  let partialPick ← resolveNamedDeckPrefix ready link [third] [fifth, first, second, fourth]
  let short ← resolveNamedDeckPrefix withFifth link [bottom] [fifth]
  let empty ← resolveNamedDeckPrefix initial link [] []
  let banished := Zone.player opponent .banished
  let ids := (result.zone banished).filterMap (fun id => (result.cardDefOf? id).map (·.id))
  return ids.isPerm [blue.id, red.id] &&
    (result.zone banished).all (fun id => (result.obj? id).any (fun obj => !obj.faceDown)) &&
    result.zone deck == [fifth, second, fourth, bottom] &&
    partialPick.zone deck == [fifth, first, second, fourth, bottom] &&
    short.zone deck == [fifth] && (empty.zone deck).isEmpty &&
    decide (result.physIds.Perm ready.physIds) &&
    (resolveNamedDeckPrefix ready { link with damageDealt := 3 }
      [first, third] [fifth, second, fourth]).isNone &&
    (resolveNamedDeckPrefix ready link [] [first, second, third, fourth, fifth]).isNone &&
    (resolveNamedDeckPrefix ready link [first, second] [third, fourth, fifth]).isNone &&
    (resolveNamedDeckPrefix ready link [first, first] [second, third, fourth, fifth]).isNone &&
    (resolveNamedDeckPrefix ready link [first, bottom] [second, third, fourth, fifth]).isNone &&
    (resolveNamedDeckPrefix ready link [first, third] [bottom, second, fourth]).isNone

#guard sameNameDeckScenario == some true

end FabTest.CruGuardianSimulations

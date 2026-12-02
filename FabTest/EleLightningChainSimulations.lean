module

import FabTest.EleFusionFixtures
import FabCards.ThroughEle
meta import FabTest.EleFusionFixtures
meta import FabCards.ThroughEle

/-! # Tales of Aria Lightning events on an open combat chain -/

namespace FabTest.EleLightningChainSimulations

open Fab FabTest.CruSimulationFixtures FabTest.EleFusionFixtures

private def board (cards : List CardDef) : GameState :=
  let initial : GameState :=
    { config := GameConfig.ccDuel, cards := ⟨cards⟩, turn := 3, active := some payer
      turnOrder := [payer, opponent], phase := .actionPhase, pending := [.priority payer 0] }
  ((initial.setLife payer 30).setLife opponent 30).setPool payer { actionPoints := 3 }

private def attack (name : String) (talent : Talent) (power defense : Int) : CardDef :=
  { id := ⟨name⟩
    front := { name, types := [.action], subtypes := [.attack], power := some power, defense := some defense,
               cost := some { actionPoints := 1 }, supertypes := [.talent talent] } }

private def lightning (tags : List Supertype) : Bool :=
  [Supertype.talent .lightning, .talent .elemental].any tags.contains

private def play (id : ObjId) : Action := ⟨.player payer, .playCard id⟩

private def begin (state : GameState) (obj : ObjId) : Option GameState :=
  runActions state (play obj :: (passBoth ++ passBoth))

-- ELE174 distinguishes the zone where a defender was declared. The
-- additional damage is a separate event before ordinary combat damage.
private def mark (talent : Talent) (fromHand take removed : Bool) : Option Bool := do
  let equipment ← FabCards.throughEleDB.find? ⟨"ELE_174"⟩
  let defense : CardDef :=
    { id := ⟨"simulation-lightning-other-zone-defender"⟩
      front := { name := "Test defending equipment in another zone", types := [.equipment], subtypes := [.arms],
                 defense := some 1 } }
  let threat := attack "Test attack defended from hand or arena" talent 5 2
  let wall := attack "Test card defending from hand" .ice 3 1
  let (equipped, source) ← placeCard (board [equipment, defense, threat, wall]) payer .arms equipment
  let (holding, id) ← placeInHand equipped payer threat
  let (ready, block) ← placeCard holding opponent (if fromHand then .hand else .arms) (if fromHand then wall else defense)
  let defending ← begin ready id
  let (blocked, events) ← (step 64 defending ⟨.player opponent, .defendCard block⟩).toOption
  let chain ← blocked.combat.bind CombatChain.activeLink?
  let observes := events.any fun
    | .moved old _ (.player who .hand) .combatChain => old == block && who == opponent
    | _ => false
  let qualifies := observes && lightning chain.attackLki.supertypes
  let declared ← runActions blocked [⟨.player opponent, .defendDone⟩]
  let (prepared, es) ← if qualifies then do
      let [trigger] ← some declared.pendingTriggers | none
      let announced ← runActions declared [⟨.player payer, .pickTriggerStart payer⟩,
        ⟨.player payer, .pickTrigger trigger.id⟩]
      let responding ← if removed then
          (moveRuleObj announced source (.player payer .graveyard)).map Prod.fst
        else some announced
      let choice ← runActions responding passBoth
      if removed then some (choice, []) else (step 64 choice ⟨.player payer, .pickMay take⟩).toOption
    else some (declared, [])
  let damaged ← runActions prepared (passBoth ++ passBoth)
  let sacrificed := qualifies && take && !removed
  return observes == fromHand && qualifies == (fromHand && talent != .earth) &&
    declared.pendingTriggers.length == (if qualifies then 1 else 0) &&
    (prepared.locate source).isNone == (sacrificed || (qualifies && removed)) &&
    es.contains (.damageDealt opponent .generic 1) == sacrificed &&
    prepared.lifeOf opponent == (if sacrificed then 29 else 30) &&
    damaged.lifeOf opponent == (if sacrificed then 25 else 26)

#guard [.lightning, .elemental, .earth].all fun talent =>
  [true, false].all fun hand => [true, false].all fun take => [true, false].all fun removed =>
    mark talent hand take removed == some true

-- ELE186–ELE188 increase qualified positive events before prevention.
-- A second link sees the effect while the first card remains on the chain.
private def ball (power : Int) (talent : Talent) (block : Bool) : Option Bool := do
  let ball ← FabCards.throughEleDB.find? ⟨if power == 3 then "ELE_186_R" else
    if power == 2 then "ELE_187_Y" else "ELE_188_B"⟩
  let next := attack "Test later action on the same chain" talent 2 1
  let wall := attack "Test defense completely covering the first link" .earth 1 9
  let (held, first) ← placeInHand (board [ball, next, wall]) payer ball
  let (withNext, second) ← placeInHand held payer next
  let (withLast, third) ← placeInHand withNext payer next
  let (ready, blockId) ← placeInHand withLast opponent wall
  let incoming ← begin ready first
  let [origin] ← some (incoming.zone .combatChain) | none
  let combat (state : GameState) (full : Bool) : Option (GameState × Nat) := do
    let guarded ← if full then runActions state [⟨.player opponent, .defendCard blockId⟩] else some state
    let dealt ← runActions guarded (⟨.player opponent, .defendDone⟩ :: (passBoth ++ passBoth))
    let last ← dealt.combat.bind CombatChain.activeLink?
    let window ← runActions dealt passBoth
    return (window, last.damageDealt)
  let (window, firstDamage) ← combat incoming block
  let follow ← begin window second
  let chain ← follow.combat
  let active ← chain.activeLink?
  let live ← active.attack
  let (arcane, _, _) := execPrim follow payer live [] (.dealDamage .arcane (.seated opponent) (.const 1))
  let (openChain, secondDamage) ← combat arcane false
  let ended ← runActions openChain passBoth
  let later ← begin ended third
  let (finished, thirdDamage) ← combat later false
  let qualifies := talent != .earth
  return firstDamage == (if block then 0 else (power + 1).toNat) && chain.links.length == 2 &&
    follow.locate origin == some .combatChain &&
    arcane.arcaneDamageFrom live == (if qualifies then 2 else 1) &&
    secondDamage == (if qualifies then 3 else 2) && thirdDamage == 2 &&
    (ended.locate origin).isNone && finished.lifeOf opponent ==
      30 - Int.ofNat (firstDamage + secondDamage + thirdDamage + (if qualifies then 2 else 1))

#guard [3, 2, 1].all fun power => [.lightning, .elemental, .earth].all fun talent =>
  [true, false].all fun block => ball power talent block == some true

private def resolveLightTriggers (state : GameState) (fuel : Nat) : Option (GameState × List Event) := do
  if (state.zone .stack).isEmpty && state.pendingTriggers.isEmpty then return (state, [])
  let remaining + 1 := fuel | none
  let ready ← if state.pendingTriggers.isEmpty then some state else
    let order : Action := ⟨.player payer, .pickTriggerStart payer⟩
    let picks := state.pendingTriggers.map fun trigger => Action.mk (.player payer) (.pickTrigger trigger.id)
    runActions state (order :: picks)
  let passed ← runActions ready [⟨.player payer, .pass⟩]
  let (resolved, events) ← (step 64 passed ⟨.player opponent, .pass⟩).toOption
  let (finished, later) ← resolveLightTriggers resolved remaining
  return (finished, events ++ later)

-- The same event must meet the threshold by itself. Equipment on the
-- combat chain still counts, and equipment entering later is also affected.
private def lightItUp (fused : Bool) (block : Nat) : Option Bool := do
  let arrow ← FabCards.throughEleDB.find? ⟨"ELE_036_Y"⟩
  let bow : CardDef :=
    { id := ⟨"simulation-light-it-up-bow"⟩
      front := { name := "Test Light it Up bow", types := [.weapon], subtypes := [.bow, .twoHanded] } }
  let gear (name : String) (kind : Subtype) : CardDef :=
    { id := ⟨name⟩
      front :=
        { name, types := [.equipment], subtypes := [kind], defense := some 3
          abilities := [.activated .instant false {} [] none false { body := .nop }] } }
  let arms := gear "Test Light it Up chain equipment" .arms
  let boots := gear "Test Light it Up arena equipment" .legs
  let helm := gear "Test Light it Up later equipment" .head
  let hero : CardDef :=
    { id := ⟨"simulation-light-it-up-hero"⟩
      front := { boots.front with name := "Test Light it Up hero", types := [.hero], subtypes := [] } }
  let lightning := attack "Test Lightning reveal card" .lightning 1 1
  let wall := attack "Test fully blocking card" .earth 1 4
  let base := (board [arrow, bow, arms, boots, helm, hero, lightning, wall]).setPool payer
    { actionPoints := 1, resources := 1 }
  let (armed, _) ← placeCard base payer .weapon bow
  let (loaded, source) ← placeCard armed payer .arsenal arrow
  let (holding, proof) ← placeInHand loaded payer lightning
  let (withArms, armId) ← placeCard holding opponent .arms arms
  let (withBoots, bootId) ← placeCard withArms opponent .legs boots
  let (withHero, heroId) ← placeCard withBoots opponent .hero hero
  let (ready, blocker) ← placeInHand withHero opponent wall
  let (paid, _) ← playSingleFusion ready payer source proof fused
  let defending ← runActions paid (passBoth ++ passBoth)
  let blocks := if block == 2 then [blocker] else if block == 1 then [armId] else []
  let guard := blocks.map fun id => Action.mk (.player opponent) (.defendCard id)
  let dealt ← runActions defending (guard ++ [⟨.player opponent, .defendDone⟩] ++ passBoth ++ passBoth)
  let (resolved, events) ← resolveLightTriggers dealt 5
  let (equipped, helmId) ← placeCard resolved opponent .head helm
  let allowed (s : GameState) (id : ObjId) :=
    let priority := { s with pending := [.priority opponent 0] }
    (legalActions priority).contains ⟨.player opponent, .activateAbility id 0 none⟩
  let combatDamage := if block == 0 then 4 else if block == 1 then 1 else 0
  let bonus := if fused && combatDamage > 0 then 2 else 0
  let locked := combatDamage >= 2 || bonus == 2
  let nextTurn := { equipped.finishTurnEffects with turn := equipped.turn + 1, active := some opponent }
  return dealt.controlledEquipmentCount opponent == 2 && dealt.lifeOf opponent == 30 - combatDamage &&
    resolved.lifeOf opponent == 30 - combatDamage - bonus &&
    (events.filterMap fun event => match event with
      | .damageDealt target .generic amount => if target == opponent then some amount else none
      | _ => none) == (if bonus == 0 then [] else [2]) &&
    allowed equipped bootId == !locked && allowed equipped helmId == !locked && allowed equipped heroId &&
    allowed nextTurn bootId == !locked && allowed nextTurn.finishTurnEffects bootId &&
    (resolved.characteristics bootId).any (!·.abilitiesLost)

#guard [true, false].all fun fused => [0, 1, 2].all fun block => lightItUp fused block == some true

end FabTest.EleLightningChainSimulations

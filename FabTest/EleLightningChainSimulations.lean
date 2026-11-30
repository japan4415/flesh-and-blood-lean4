module

import FabTest.CruSimulationFixtures
meta import FabTest.CruSimulationFixtures

/-! # Tales of Aria Lightning events on an open combat chain -/

namespace FabTest.EleLightningChainSimulations

open Fab FabTest.CruSimulationFixtures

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
private def mark (talent : Talent) (fromHand take : Bool) : Option Bool := do
  let equipment : CardDef :=
    { id := ⟨"simulation-lightning-defended-from-hand-equipment"⟩
      front := { name := "Test sacrificial Lightning head equipment", types := [.equipment], subtypes := [.head],
                 defense := some 0 } }
  let defense : CardDef :=
    { id := ⟨"simulation-lightning-other-zone-defender"⟩
      front := { name := "Test defending equipment in another zone", types := [.equipment], subtypes := [.arms],
                 defense := some 1 } }
  let threat := attack "Test attack defended from hand or arena" talent 5 2
  let wall := attack "Test card defending from hand" .ice 3 1
  let (equipped, source) ← placeCard (board [equipment, defense, threat, wall]) payer .head equipment
  let (holding, id) ← placeInHand equipped payer threat
  let (ready, block) ← placeCard holding opponent (if fromHand then .hand else .arms) (if fromHand then wall else defense)
  let defending ← begin ready id
  let (blocked, events) ← (step 64 defending ⟨.player opponent, .defendCard block⟩).toOption
  let chain ← blocked.combat.bind CombatChain.activeLink?
  let live ← chain.attack
  let observes := events.any fun
    | .moved old _ (.player who .hand) .combatChain => old == block && who == opponent
    | _ => false
  let qualifies := observes && lightning chain.attackLki.supertypes
  let reaction ← runActions blocked (⟨.player opponent, .defendDone⟩ :: passBoth)
  let (prepared, es) ← if qualifies then do
      let body := Effect.may (.prim (.destroy (.declared source))) (.prim (.dealDamage .physical (.seated opponent) (.const 1)))
      let work := Frame.run payer live false [] [body]
      let (choice, _) ← (advance 64 { reaction with pending := work :: reaction.pending } []).toOption
      (step 64 choice ⟨.player payer, .pickMay take⟩).toOption
    else some (reaction, [])
  let damaged ← runActions prepared passBoth
  let sacrificed := qualifies && take
  return observes == fromHand && qualifies == (fromHand && talent != .earth) &&
    (prepared.locate source).isNone == sacrificed &&
    es.contains (.damageDealt opponent .physical 1) == sacrificed &&
    prepared.lifeOf opponent == (if sacrificed then 29 else 30) &&
    damaged.lifeOf opponent == (if sacrificed then 25 else 26)

#guard [.lightning, .elemental, .earth].all fun talent =>
  [true, false].all fun hand => [true, false].all fun take => mark talent hand take == some true

-- ELE186–ELE188 increase qualified positive events before prevention.
-- A second link sees the effect while the first card remains on the chain.
private def ball (power : Int) (talent : Talent) (block : Bool) : Option Bool := do
  let base := attack "Test Lightning attack creating a chain replacement" .lightning power 0
  let ball := { base with front := { base.front with keywords := [.goAgain] } }
  let next := attack "Test later action on the same chain" talent 2 1
  let wall := attack "Test defense completely covering the first link" .earth 1 9
  let (held, first) ← placeInHand (board [ball, next, wall]) payer ball
  let (withNext, second) ← placeInHand held payer next
  let (withLast, third) ← placeInHand withNext payer next
  let (ready, blockId) ← placeInHand withLast opponent wall
  let incoming ← begin ready first
  let [origin] ← some (incoming.zone .combatChain) | none
  let replace (state : GameState) (link : ChainLink) : GameState :=
    if state.locate origin != some .combatChain || !lightning link.attackLki.supertypes then state else
      let adjustment : ReplacementEffect :=
        { id := state.nextTimestamp, source := origin, controller := payer,
          stage := .selfOrIdentity, action := .modifyDamage 1 }
      { state with activeReplacements := state.activeReplacements ++ [adjustment] }
  let combat (state : GameState) (full : Bool) : Option (GameState × Nat) := do
    let link ← state.combat.bind CombatChain.activeLink?
    let guarded ← if full then runActions state [⟨.player opponent, .defendCard blockId⟩] else some state
    let ready ← runActions guarded (⟨.player opponent, .defendDone⟩ :: passBoth ++ [⟨.player payer, .pass⟩])
    let (waiting, events) ← applyFrame ready ⟨.player opponent, .pass⟩
    let (dealt, _) ← (advance 64 (replace waiting link) events).toOption
    let last ← dealt.combat.bind CombatChain.activeLink?
    let settled := { dealt with activeReplacements := state.activeReplacements }
    let window ← runActions settled passBoth
    return (window, last.damageDealt)
  let (window, firstDamage) ← combat incoming block
  let follow ← begin window second
  let chain ← follow.combat
  let active ← chain.activeLink?
  let live ← active.attack
  let marked := replace follow active
  let (arcane, _, _) := execPrim marked payer live [] (.dealDamage .arcane (.seated opponent) (.const 1))
  let arcane := { arcane with activeReplacements := [] }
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

end FabTest.EleLightningChainSimulations

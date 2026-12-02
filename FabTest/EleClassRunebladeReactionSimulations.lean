module

import FabTest.CruSimulationFixtures
import FabCards.ThroughEle
meta import FabTest.CruSimulationFixtures
meta import FabCards.ThroughEle

/-! # Tales of Aria Runeblade reaction and timing rules -/

namespace FabTest.EleClassRunebladeReactionSimulations

open Fab FabTest.CruSimulationFixtures

private def board (cards : List CardDef) (active : PlayerId := payer) : GameState :=
  let initial : GameState :=
    { config := GameConfig.ccDuel, cards := ⟨cards⟩, turn := 3, active := some active
      turnOrder := [payer, opponent], phase := .actionPhase, pending := [.priority active 0] }
  ((initial.setLife payer 30).setLife opponent 30).setPool active { resources := 4, actionPoints := 1 }

private def attack (name : String) (power : Int) : CardDef :=
  { id := ⟨name⟩
    front := { name, types := [.action], subtypes := [.attack], power := some power, defense := some 3,
               cost := some { actionPoints := 1 } } }

private def arcane (state : GameState) (source : ObjId) (recipient : PlayerId) (amount : Nat) : GameState :=
  (execPrim state payer source [] (.dealDamage .arcane (.seated recipient) (.const amount))).1

-- ELE225 requires a paid non-attack action this turn and can be activated
-- only in the attacking hero's reaction window. Sacrifice precedes the grant.
private def hides (prior : Bool) : Option Bool := do
  let gear : CardDef :=
    { id := ⟨"simulation-runeblade-reaction-grant-boots"⟩
      front := { name := "Test Runeblade reaction equipment", types := [.equipment], subtypes := [.legs],
                 defense := some 0, supertypes := [.class_ .runeblade],
                 abilities := [.activated .attackReaction false { resources := 1 } [{ cost := .destroySelf }]
                   (some .nonAttackActionPlayedThisTurn) false
                   { body := .grant (.obj (.slot 0)) (.grantKeyword .goAgain) .thisChainLink,
                     targets := [{ kind := .attackAction }] }] } }
  let utility : CardDef :=
    { id := ⟨"simulation-runeblade-reaction-earlier-action"⟩
      front := { name := "Test earlier non-attack action", types := [.action], keywords := [.goAgain],
                 cost := some { actionPoints := 1 } } }
  let strike := attack "Test target of the equipment reaction" 3
  let (equipped, source) ← placeCard (board [gear, utility, strike]) payer .legs gear
  let (held, setup) ← placeInHand equipped payer utility
  let (ready, id) ← placeInHand held payer strike
  let started ← if prior then runActions ready (⟨.player payer, .playCard setup⟩ :: passBoth) else some ready
  let defending ← runActions started (⟨.player payer, .playCard id⟩ :: (passBoth ++ passBoth))
  let live ← (defending.combat.bind CombatChain.activeLink?).bind (·.attack)
  let response ← runActions defending (⟨.player opponent, .defendDone⟩ :: passBoth)
  let activate : Action := ⟨.player payer, .activateAbility source 0 (some live)⟩
  let used ← if prior then runActions response [activate] else some response
  let resolved ← if prior then runActions used passBoth else some used
  let active ← resolved.combat.bind CombatChain.activeLink?
  let dealt ← runActions resolved (passBoth ++ passBoth)
  return !(legalActions defending).contains activate && (legalActions response).contains activate == prior &&
    (used.locate source).isNone == prior && (used.poolOf payer).resources == (if prior then 3 else 4) &&
    linkHasKeyword resolved active .goAgain == prior && dealt.lifeOf opponent == 27 &&
    (dealt.poolOf payer).actionPoints == (if prior then 1 else 0)

#guard [true, false].all fun prior => hides prior == some true

-- ELE227–ELE229 deal arcane damage during the reaction. Any actual
-- arcane damage by the defender this turn qualifies for the defense bonus.
private def sigil (cardId : String) (defense : Nat) (prior prevented : Bool) : Option Bool := do
  let card ← FabCards.throughEleDB.find? ⟨cardId⟩
  let threat := attack "Test attacking hero receiving a reaction" 6
  let (held, source) ← placeInHand (board [card, threat] opponent) opponent threat
  let (ready, reaction) ← placeInHand held payer card
  let history := if prior then arcane ready reaction opponent 1 else ready
  let shield := if prevented then
    (execPrim history opponent source [] (.preventNextDamage .controller (.const 1) .thisTurn (some .arcane))).1
    else history
  let rival := passBoth.reverse
  let defending ← runActions shield (⟨.player opponent, .playCard source⟩ :: (rival ++ rival))
  let window ← runActions defending (⟨.player payer, .defendDone⟩ :: rival ++ [⟨.player opponent, .pass⟩])
  let paid ← runActions window [⟨.player payer, .playCard reaction⟩]
  let resolved ← runActions paid passBoth
  let link ← resolved.combat.bind CombatChain.activeLink?
  let qualifies := resolved.arcaneDamageThisTurn.any (fun hit => hit.controller == payer && hit.amount > 0)
  let ended ← runActions resolved rival
  let bonus := if prior || !prevented then 1 else 0
  return (paid.poolOf payer).resources == 0 && qualifies == (prior || !prevented) &&
    linkTotalDefense resolved link == defense + bonus &&
    resolved.lifeOf opponent == 30 - (if prior then 1 else 0) - (if prevented then 0 else 1) &&
    ended.lifeOf payer == 24 + Int.ofNat (defense + bonus)

#guard [("ELE_227_R", 3), ("ELE_228_Y", 2), ("ELE_229_B", 1)].all fun (id, defense) =>
  [true, false].all fun prior => [true, false].all fun prevented => sigil id defense prior prevented == some true

private inductive Earlier where
  | none | attack | defend
  deriving BEq

-- ELE224 observes an actual earlier attack or defense with an attack
-- action. Paying adds a counter before the timing permission resolves.
private def creepers (previous : Earlier) (enough : Bool) : Option Bool := do
  let bind := CounterKind.named "bind"
  let filter : CardFilter := { types := [.action], excludeSubtypes := [.attack] }
  let timing := Effect.grant (.player .controller) (.nextCardAsInstant filter) .thisTurn
  let shoes : CardDef :=
    { id := ⟨"simulation-runeblade-timing-bind-equipment"⟩
      front := { name := "Test Runeblade timing equipment", types := [.equipment], subtypes := [.legs],
                 keywords := [.bladeBreak], defense := some 1,
                 abilities := [.activated .instant true { resources := 1 } [] none false { body := timing },
                   .triggered .onStartOfEndPhase false none none { body := .nop }] } }
  let spell : CardDef :=
    { id := ⟨"simulation-runeblade-timing-grants-action-point"⟩
      front := { name := "Test non-attack action played with timing permission", types := [.action],
                 keywords := [.goAgain], cost := some { actionPoints := 1 } } }
  let threat := attack "Test attack action for prior combat" 2
  let user := if previous == .defend then opponent else payer
  let start := (board [shoes, spell, threat] user).setPool payer { resources := 2, actionPoints := 1 }
  let (equipped, id) ← placeCard start payer .legs shoes
  let binding := updateSingleObject equipped id (fun obj => obj.addCounterVal bind 1)
  let (held, action) ← placeInHand binding payer spell
  let (withEarlier, former) ← placeInHand held user threat
  let (ready, blocker) ← placeInHand withEarlier payer threat
  let (state, qualifies) ← match previous with
    | .none => some (ready, false)
    | .attack => do
      let paid ← runActions ready [⟨.player payer, .playCard former⟩]
      let entry ← runActions paid (passBoth ++ passBoth)
      let closed ← runActions entry (⟨.player opponent, .defendDone⟩ :: (passBoth ++ passBoth ++ passBoth ++ passBoth))
      some (closed, paid.attackActionCardsPlayedThisTurn.contains payer)
    | .defend => do
      let rival := passBoth.reverse
      let entry ← runActions ready (⟨.player opponent, .playCard former⟩ :: (rival ++ rival))
      let (guarded, events) ← (step 64 entry ⟨.player payer, .defendCard blocker⟩).toOption
      let actual := events.any fun
        | .moved old live (.player who .hand) .combatChain =>
          who == payer && old == blocker && (guarded.objectFace? live).any (cardFaceMatches .attackAction)
        | _ => false
      let current ← runActions guarded (⟨.player payer, .defendDone⟩ :: rival ++ [⟨.player opponent, .pass⟩])
      some (current, actual)
  if !qualifies then return previous == .none && (state.obj? id).any (fun o => o.counterCount bind == 1) else
    let activated : Action := ⟨.player payer, .activateAbility id 0 none⟩
    let paid ← runActions state [activated]
    let counters := updateSingleObject paid id (fun obj => obj.addCounterVal bind 1)
    let allowed ← runActions counters passBoth
    let cast : Action := ⟨.player payer, .playCard action true⟩
    let reopened := { allowed with pending := [.priority payer 0] }
    let charged ← runActions reopened [cast]
    let result ← runActions charged passBoth
    let ensured := arcane (arcane result id opponent 1) id opponent (if enough then 1 else 0)
    let phase := beginEndPhase { ensured with active := some payer } payer []
    let check := ensured.arcaneDamageThisTurn.foldl (fun total hit =>
      if hit.controller == payer then total + hit.amount else total) 0
    let count := ((ensured.obj? id).map (·.counterCount bind)).getD 0
    let trigger := phase.pendingTriggers.map fun t =>
      { t with effect := if check < count then .prim (.destroy .self_) else .nop }
    let pending := { phase with pendingTriggers := trigger, pending := [.flushTriggers, .resolveStack] }
    let (choosing, _) ← (advance 64 pending []).toOption
    let [layer] ← some choosing.pendingTriggers | none
    let ended ← runActions choosing [⟨.player payer, .pickTriggerStart payer⟩, ⟨.player payer, .pickTrigger layer.id⟩]
    return count == 2 && (paid.poolOf payer).resources == 1 && !(legalActions reopened).contains activated &&
      (result.poolOf payer).actionPoints == 1 &&
      (ended.locate id).isSome == enough

#guard [.none, .attack, .defend].all fun before => [true, false].all fun enough =>
  creepers before enough == some true

-- ELE226 supplies arcane damage to attack action cards while the
-- aura is present and expires at its controller's end phase.
private def sting (self : Bool) : Option Bool := do
  let target := if self then payer else opponent
  let area := Zone.player payer .permanent
  let spell : CardDef :=
    { id := ⟨"simulation-runeblade-aura-granting-on-attack"⟩
      front := { name := "Test Runeblade aura granting a temporary attack trigger", types := [.action],
                 subtypes := [.aura], keywords := [.goAgain], cost := some { actionPoints := 1 }, defense := some 2,
                 abilities := [.triggered .onStartOfEndPhase false none none { body := .prim (.destroy .self_) }] } }
  let hit := attack "Test qualifying attack action on aura turn" 2
  let weapon : CardDef :=
    { id := ⟨"simulation-runeblade-aura-excluded-weapon"⟩
      front := { name := "Test excluded weapon", types := [.weapon], subtypes := [.oneHanded], power := some 2,
                 abilities := [.activated .action true {} [] none false { body := .prim .weaponAttack }] } }
  let (equipped, blade) ← placeCard ((board [spell, hit, weapon]).setPool payer { actionPoints := 3 }) payer .weapon weapon
  let (holding, source) ← placeInHand equipped payer spell
  let (withAttack, first) ← placeInHand holding payer hit
  let (ready, second) ← placeInHand withAttack payer hit
  let play (id : ObjId) : Action := ⟨.player payer, .playCard id⟩
  let entered ← runActions ready (play source :: passBoth)
  let [aura] ← some (entered.zone area) | none
  let attackOne (state : GameState) (action : Action) : Option (GameState × Nat) := do
    let paid ← runActions state [action]
    let layer ← (paid.zone .stack).head?
    let info ← paid.layerMeta.get? layer.n
    let reward : Ability := .triggered .onAttack false none none
      { body := .prim (.dealDamage .arcane (.seated target) (.const 1)) }
    let eligible := state.locate aura == some area &&
      (paid.objectFace? layer).any (cardFaceMatches .attackAction)
    let amended := if eligible then
      { paid with layerMeta := paid.layerMeta.insert layer.n { info with attackAbilities := [reward] } } else paid
    let attacking ← runActions amended passBoth
    let fired := attacking.pendingTriggers.length
    let resolved ← if eligible then do
      let [trigger] ← some attacking.pendingTriggers | none
      runActions attacking ([⟨.player payer, .pickTriggerStart payer⟩, ⟨.player payer, .pickTrigger trigger.id⟩] ++ passBoth)
      else some attacking
    let defense ← runActions resolved passBoth
    let closed ← runActions defense (⟨.player opponent, .defendDone⟩ :: (passBoth ++ passBoth ++ passBoth ++ passBoth))
    return (closed, fired)
  let (swung, noWeapon) ← attackOne entered ⟨.player payer, .attackWeapon blade⟩
  let (used, fromCard) ← attackOne swung (play first)
  let atEnd := beginEndPhase used payer []
  let waiting := { atEnd with pending := [.flushTriggers, .resolveStack] }
  let (choosing, _) ← (advance 64 waiting []).toOption
  let [endTrigger] ← some choosing.pendingTriggers | none
  let ended ← runActions choosing [⟨.player payer, .pickTriggerStart payer⟩, ⟨.player payer, .pickTrigger endTrigger.id⟩]
  let newer := { ended with phase := .actionPhase, turn := ended.turn + 2, pending := [.priority payer 0] }
  let (later, noAura) ← attackOne newer (play second)
  return noWeapon == 0 && fromCard == 1 && noAura == 0 && (ended.zone area).isEmpty &&
    used.arcaneDamageDealtTo payer target == 1 &&
    later.lifeOf opponent == (if self then 24 else 23) && later.lifeOf payer == (if self then 29 else 30)

#guard [true, false].all fun self => sting self == some true

-- Singeing Steelblade triggers before defense and can target either hero.
private def singeing (cardId : String) (power : Nat) (self : Bool) : Option Bool := do
  let card ← FabCards.throughEleDB.find? ⟨cardId⟩
  let (ready, source) ← placeInHand (board [card]) payer card
  let paid ← runActions ready [⟨.player payer, .playCard source⟩]
  let announced ← runActions paid passBoth
  let [trigger] ← some announced.pendingTriggers | none
  let picking ← runActions announced [⟨.player payer, .pickTriggerStart payer⟩]
  let target := if self then payer else opponent
  let choosing (player : PlayerId) : Action := ⟨.player payer, .pickTrigger trigger.id (some player)⟩
  let stacked ← runActions picking [choosing target]
  let after ← runActions stacked passBoth
  let defense ← runActions after passBoth
  let ended ← runActions defense (⟨.player opponent, .defendDone⟩ :: (passBoth ++ passBoth))
  let link ← ended.combat.bind CombatChain.activeLink?
  return [payer, opponent].all (fun player => (legalActions picking).contains (choosing player)) &&
    (paid.poolOf payer).resources == 3 && after.lifeOf payer == (if self then 29 else 30) &&
    after.lifeOf opponent == (if self then 30 else 29) && link.damageDealt == power &&
    ended.lifeOf opponent == after.lifeOf opponent - Int.ofNat power

#guard [("ELE_230_R", 4), ("ELE_231_Y", 3), ("ELE_232_B", 2)].all fun (id, power) =>
  [true, false].all fun self => singeing id power self == some true

end FabTest.EleClassRunebladeReactionSimulations

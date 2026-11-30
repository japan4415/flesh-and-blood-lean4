module

import FabTest.CruSimulationFixtures
meta import FabTest.CruSimulationFixtures

/-! # Monarch Brute draw, discard, and combat simulations -/

namespace FabTest.MonGenericBruteSimulations

open Fab FabTest.CruSimulationFixtures

private def table (cards : List CardDef) : GameState :=
  let base : GameState :=
    { config := GameConfig.ccDuel, cards := ⟨cards⟩, turn := 2, active := some payer
      turnOrder := [payer, opponent], phase := .actionPhase, pending := [.priority payer 0] }
  ((base.setLife payer 25).setLife opponent 25).setPool payer { resources := 5, actionPoints := 2 }

private def play (id : ObjId) : Action := ⟨.player payer, .playCard id⟩

private def defend (id : ObjId) : Action := ⟨.player opponent, .defendCard id⟩

private def damage (state : GameState) : Option GameState :=
  runActions state (⟨.player opponent, .defendDone⟩ :: (passBoth ++ passBoth))

private def strike (name : String) (power : Int) (cost : Nat) (defense : Option Int := none) : CardDef :=
  { id := ⟨name⟩
    front := { name, types := [.action], subtypes := [.attack], power := some power, defense,
               cost := some { resources := cost, actionPoints := 1 } } }

private def high : CardDef := strike "Test random discard power six" 6 0

private def low : CardDef := strike "Test random discard power five" 5 0

private def drawDiscard : Effect :=
  .seqL [.prim (.draw .controller (.const 1)), .prim (.discardRandom .controller (.const 1))]

private def seed (state : GameState) : Option GameState := do
  let (withPrior, _) ← placeInHand state payer low
  (placeCard withPrior payer .deck high).map Prod.fst

private def sampleHand (state : GameState) (chooseHigh : Bool) : Option (GameState × Bool) := do
  let hand := state.zone (.player payer .hand)
  let selected ← hand.find? fun id =>
    (state.cardDefOf? id).any (·.id == (if chooseHigh then high.id else low.id))
  let action : Action := ⟨.chance, .shuffleOrder (selected :: hand.erase selected)⟩
  let (resolved, es) ← (step 64 state action).toOption
  let [discarded] ← some (es.filterMap fun
    | .discarded p id => if p == payer then some id else none
    | _ => none) | none
  let result := (resolved.objectFace? discarded).any (cardFaceMatches { minPower := some 6 })
  return (resolved, result)

private def runEffect (state : GameState) (source : ObjId) (effect : Effect) : Option GameState :=
  ((advance 64 { state with pending := .run payer source false [] [effect] :: state.pending } []).toOption).map Prod.fst

-- MON221 draws before the sampled discard. Only that discard changes the
-- weapon's power, and the weapon remains limited to one attack this turn.
private def meataxeScenario (chooseHigh : Bool) : Option Bool := do
  let axe : CardDef :=
    { id := ⟨"simulation-discard-trigger-axe"⟩
      front := { name := "Test draw-discard axe", types := [.weapon], subtypes := [.axe, .twoHanded],
                 power := some 3, abilities := [.activated .action true { resources := 2 } [] none false
                   { body := .prim .weaponAttack }] } }
  let (equipped, source) ← placeCard (table [axe, high, low]) payer .weapon axe
  let ready ← seed equipped
  let swing : Action := ⟨.player payer, .attackWeapon source⟩
  let attacking ← runActions ready (swing :: passBoth)
  let drawing ← runEffect attacking source drawDiscard
  let (discarded, qualifies) ← sampleHand drawing chooseHigh
  let buff : ContinuousEffect :=
    { id := discarded.nextTimestamp, source, controller := payer, target := .obj source
      op := .addPower 2, duration := .thisTurn, timestamp := ⟨discarded.nextTimestamp⟩ }
  let enhanced := if qualifies then { discarded with activeEffects := buff :: discarded.activeEffects } else discarded
  let defending ← runActions enhanced passBoth
  let link ← defending.combat.bind CombatChain.activeLink?
  let hit ← damage defending
  let closed ← runActions hit (passBoth ++ passBoth)
  return qualifies == chooseHigh && linkAttackPower defending link == (if chooseHigh then 5 else 3) &&
    hit.lifeOf opponent == (if chooseHigh then 20 else 22) &&
    (discarded.zone (.player payer .hand)).length == 1 && (discarded.zone (.player payer .deck)).isEmpty &&
    (closed.poolOf payer).resources == 3 && (closed.poolOf payer).actionPoints == 1 &&
    !(legalActions closed).contains swing && objEffectivePower (closed.expireEffects .thisTurn) source == some 3

#guard meataxeScenario true == some true
#guard meataxeScenario false == some true

-- MON226–MON228 can be played and pitched, and have no defense value.
private def bigTreeScenario (power : Int) (pitch : Nat) (color : ColorStrip) : Option Bool := do
  let prototype := strike "Test attack without defense" power 2
  let tree := { prototype with front := { prototype.front with pitch := some pitch, color := some color } }
  let ordinary := strike "Test opposing attack" 1 0
  let borrowing := strike "Test attack funded by pitch" 1 pitch
  let deck := table [tree, ordinary, borrowing]
  let (withAttack, id) ← placeInHand deck payer tree
  let defending ← runActions withAttack (play id :: (passBoth ++ passBoth))
  let hit ← damage defending
  let (withPayment, payment) ← placeInHand (deck.setPool payer { actionPoints := 1 }) payer tree
  let (withCost, payable) ← placeInHand withPayment payer borrowing
  let pitching ← runActions withCost [play payable]
  let paid ← runActions pitching [⟨.player payer, .pitchCard payment⟩]
  let setup := { withAttack with active := some opponent, pending := [.priority opponent 0] }
  let (threat, rival) ← placeInHand (setup.setPool opponent { actionPoints := 1 }) opponent ordinary
  let defendingOurs ← runActions threat (⟨.player opponent, .playCard rival⟩ :: (passBoth.reverse ++ passBoth.reverse))
  let cannotDefend : Action := ⟨.player payer, .defendCard id⟩
  return hit.lifeOf opponent == 25 - power && (defending.poolOf payer).resources == 3 &&
    (paid.zone (.player payer .pitch)).length == 1 && (paid.poolOf payer).resources == 0 &&
    !(legalActions defendingOurs).contains cannotDefend && (runActions defendingOurs [cannotDefend]).isNone

#guard bigTreeScenario 7 1 .red == some true
#guard bigTreeScenario 6 2 .yellow == some true
#guard bigTreeScenario 5 3 .blue == some true


-- MON222 applies the base-power amount to the next Brute attack action
-- only after the sampled discard is at least six power.
private def tearScenario (chooseHigh : Bool) (basePower : Int) : Option Bool := do
  let spell : CardDef :=
    { id := ⟨"simulation-double-base-power-setup"⟩
      front := { name := "Test base-power setup", types := [.action], keywords := [.goAgain]
                 cost := some { actionPoints := 1, resources := 2 }, playEffect := some { body := drawDiscard } } }
  let ordinary := strike "Test non-Brute attack" 2 0
  let original := strike "Test Brute eligible attack" basePower 0
  let brute := { original with front := { original.front with supertypes := [.class_ .brute] } }
  let initial := (table [spell, ordinary, brute, high, low]).setPool payer { resources := 5, actionPoints := 3 }
  let (holding, setup) ← placeInHand initial payer spell
  let (withSkip, skip) ← placeInHand holding payer ordinary
  let (withFirst, first) ← placeInHand withSkip payer brute
  let (withSecond, second) ← placeInHand withFirst payer brute
  let ready ← seed withSecond
  let drawing ← runActions ready (play setup :: passBoth)
  let (paid, qualifies) ← sampleHand drawing chooseHigh
  let attack (state : GameState) (id : ObjId) (armed : Bool) : Option (GameState × Nat) := do
    let attacking ← runActions state (play id :: passBoth)
    let link ← attacking.combat.bind CombatChain.activeLink?
    let source ← link.attack
    let derived ← attacking.characteristics source
    let printed ← derived.basePower
    let modifier := if derived.supertypes.contains (.class_ .brute) then 1 else 0
    let physical := modifier + if armed && derived.supertypes.contains (.class_ .brute) then printed else 0
    let staged := applyChainLinkMod attacking payer source [] (.obj .currentAttack)
      (.addPower (.const physical)) .thisChainLink
    let defending ← runActions staged passBoth
    let hit ← damage defending
    let resolved ← runActions hit passBoth
    let live ← defending.combat.bind CombatChain.activeLink?
    return (resolved, linkAttackPower defending live)
  let (skipped, skipPower) ← attack paid skip qualifies
  let (empowered, firstPower) ← attack skipped first qualifies
  let (finished, nextPower) ← attack empowered second false
  let bonus := if chooseHigh then basePower else 0
  return qualifies == chooseHigh && skipPower == 2 &&
    firstPower == (1 + basePower + bonus).toNat && nextPower == (1 + basePower).toNat &&
    (paid.poolOf payer).resources == 3 && (paid.poolOf payer).actionPoints == 3 &&
    finished.lifeOf opponent == 21 - 2 * basePower - bonus

#guard [true, false].all fun highDiscard => [3, 6].all fun p =>
  tearScenario highDiscard p == some true

private inductive ExtraDefense where
  | onlyArmor | oneHand | twoHands | handAndArsenal
  deriving BEq

-- MON223–MON225 get Dominate only on the qualifying discard. Go Again is
-- evaluated after defenses, including a non-equipment reaction from arsenal.
private def pulpingScenario (power : Int) (chooseHigh : Bool) (line : ExtraDefense) : Option Bool := do
  let basic := strike "Test discard-triggered attack" power 2
  let attack := { basic with front := { basic.front with playEffect := some { body := drawDiscard } } }
  let wall := strike "Test non-equipment defender" 1 0 (some 1)
  let reaction : CardDef :=
    { id := ⟨"simulation-discard-arsenal-defense"⟩
      front := { name := "Test arsenal reaction", types := [.defenseReaction],
                 defense := some 1, cost := some {} } }
  let armor : CardDef :=
    { id := ⟨"simulation-discard-worn-armor"⟩
      front := { name := "Test equipment defender", types := [.equipment], subtypes := [.chest],
                 defense := some 1 } }
  let (holding, id) ← placeInHand (table [attack, wall, reaction, armor, high, low]) payer attack
  let (withFirst, first) ← placeInHand holding opponent wall
  let (withSecond, second) ← placeInHand withFirst opponent wall
  let (withReaction, response) ← placeCard withSecond opponent .arsenal reaction
  let (withArmor, equipment) ← placeCard withReaction opponent .chest armor
  let ready ← seed withArmor
  let drawing ← runActions ready (play id :: passBoth)
  let (sampled, qualifies) ← sampleHand drawing chooseHigh
  let active ← sampled.combat.bind CombatChain.activeLink?
  let source ← active.attack
  let prepared := if qualifies then
      applyChainLinkMod sampled payer source [] (.obj .currentAttack) (.grantKeyword .dominate) .thisChainLink
    else sampled
  let defending ← runActions prepared (passBoth ++ [defend equipment])
  let blocked ← if line == .onlyArmor then some defending else runActions defending [defend first]
  let acceptsSecond := (legalActions blocked).contains (defend second)
  let further ← if line == .twoHands && acceptsSecond then runActions blocked [defend second] else some blocked
  let responding ← runActions further (⟨.player opponent, .defendDone⟩ :: passBoth ++ [⟨.player payer, .pass⟩])
  let responseAction : Action := ⟨.player opponent, .playCard response⟩
  let finalDefense ← if line == .handAndArsenal then
      runActions responding [responseAction, ⟨.player opponent, .pass⟩, ⟨.player payer, .pass⟩]
    else some responding
  let current ← finalDefense.combat.bind CombatChain.activeLink?
  let actual := current.defending.countP fun defender =>
    (finalDefense.characteristics defender).any (fun c => !c.types.contains .equipment)
  let expected := match line with
    | .onlyArmor => 0
    | .oneHand => 1
    | .twoHands => if qualifies then 1 else 2
    | .handAndArsenal => 2
  let adjusted := if actual < 2 then
      applyChainLinkMod finalDefense payer source [] (.obj .currentAttack) (.grantKeyword .goAgain) .thisChainLink
    else finalDefense
  let finish := if line == .handAndArsenal then passBoth
    else [⟨.player opponent, .pass⟩]
  let hit ← runActions adjusted finish
  let resolved ← runActions hit passBoth
  return qualifies == chooseHigh && actual == expected &&
    acceptsSecond == (!qualifies || line == .onlyArmor) &&
    (legalActions responding).contains responseAction &&
    hit.lifeOf opponent == 26 - power + expected &&
    (resolved.poolOf payer).actionPoints == (if expected < 2 then 2 else 1)

#guard [6, 5, 4].all fun power => [true, false].all fun highDiscard =>
  [.onlyArmor, .oneHand, .twoHands, .handAndArsenal].all fun line =>
    pulpingScenario power highDiscard line == some true

end FabTest.MonGenericBruteSimulations

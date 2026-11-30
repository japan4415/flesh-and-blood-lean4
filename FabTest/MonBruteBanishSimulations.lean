module

import FabTest.CruSimulationFixtures
meta import FabTest.CruSimulationFixtures

/-! # Monarch attacks and actions with a random graveyard payment -/

namespace FabTest.MonBruteBanishSimulations

open Fab FabTest.CruSimulationFixtures

private def table (cards : List CardDef) (resources : Nat) : GameState :=
  let base : GameState :=
    { config := GameConfig.ccDuel, cards := ⟨cards⟩, turn := 2
      turnOrder := [payer, opponent], active := some payer
      phase := .actionPhase, pending := [.priority payer 0] }
  ((base.setLife payer 30).setLife opponent 30).setPool payer
    { actionPoints := 1, resources }

private def fodder (name : String) (power : Option Int) : CardDef :=
  { id := ⟨name⟩
    front := { name, types := [.action], subtypes := if power.isSome then [.attack] else []
               power, defense := some 1 } }

private def setupGraveyard (state : GameState) : Option (GameState × List ObjId) := do
  let (withHigh, high) ← placeCard state payer .graveyard (fodder "Test payment high" (some 6))
  let (withLow, low) ← placeCard withHigh payer .graveyard (fodder "Test payment low" (some 5))
  let (withBlank, blank) ← placeCard withLow payer .graveyard (fodder "Test payment blank" none)
  let (ready, smaller) ← placeCard withBlank payer .graveyard (fodder "Test payment smaller" (some 4))
  return (ready, [high, low, blank, smaller])

private def paymentCards : List CardDef :=
  [fodder "Test payment high" (some 6), fodder "Test payment low" (some 5),
   fodder "Test payment blank" none, fodder "Test payment smaller" (some 4)]

private def play (id : ObjId) : Action := ⟨.player payer, .playCard id⟩

private def defend (id : ObjId) : Action := ⟨.player opponent, .defendCard id⟩

private def sample (order : List ObjId) : Action := ⟨.chance, .shuffleOrder order⟩

-- Supply the additional payment frame while the announcement still has its
-- rollback snapshot. Use the ordinary shuffle decision and banish primitive.
private def startPayment (state : GameState) (id : ObjId) : Option (GameState × ObjId) := do
  let graveyard := Zone.player payer .graveyard
  if (state.zone graveyard).length < 3 then none else
    let (announced, _) ← applyFrame state (play id)
    let [layer] ← some (announced.zone .stack) | none
    let banish := Frame.run payer layer false [] [.prim (.banishFromGraveyard .controller .any 3)]
    return ({ announced with pending := .chanceShuffle graveyard :: banish :: announced.pending }, layer)

private def paidSix (state : GameState) (payment : List Event) : Bool :=
  payment.any fun
    | .moved old _ (.player sourcePlayer .graveyard) (.player destPlayer .banished) =>
      sourcePlayer == payer && destPlayer == payer &&
        (state.characteristics old).any fun c => c.power.any (fun p => 6 ≤ p)
    | _ => false

private def checkPayment (paid : GameState) (events : List Event) (order : List ObjId)
    (cost : Nat) : Bool :=
  let moved := events.filterMap fun
    | .moved old new (.player sourcePlayer .graveyard) (.player destPlayer .banished) =>
      if sourcePlayer == payer && destPlayer == payer then some (old, new) else none
    | _ => none
  moved.map Prod.fst == order.take 3 &&
    (paid.zone (.player payer .banished)).reverse == moved.map Prod.snd &&
    (paid.zone (.player payer .graveyard)) == order.drop 3 &&
    (paid.poolOf payer).resources == 3 - cost && (paid.poolOf payer).actionPoints == 0 &&
    paid.playRollback.isNone

private inductive Rider where
  | none | power | dominate | goAgain

private def resolveAttack (state : GameState) (rider : Rider) (qualified : Bool) : Option GameState := do
  let defending ← runActions state (passBoth ++ passBoth)
  let link ← defending.combat.bind CombatChain.activeLink?
  let source ← link.attack
  let modifier : Option ContinuousMod := if qualified then
    match rider with
    | .none => none
    | .power => some (.addPower (.const 3))
    | .dominate => some (.grantKeyword .dominate)
    | .goAgain => some (.grantKeyword .goAgain)
    else none
  return (modifier.map fun op =>
    applyChainLinkMod defending payer source [] (.obj .currentAttack) op .thisChainLink).getD defending

private def finishDamage (state : GameState) : Option GameState :=
  runActions state (⟨.player opponent, .defendDone⟩ :: (passBoth ++ passBoth))

-- MON126–MON131, MON135–MON137, MON141–MON143, MON147–MON149
private def attackScenario (power : Int) (cost : Nat) (rider : Rider) (qualifies : Bool) : Option Bool := do
  let attack : CardDef :=
    { id := ⟨"simulation-three-card-attack-payment"⟩
      front := { name := "Test attack with graveyard payment", types := [.action], subtypes := [.attack]
                 power := some power, cost := some { actionPoints := 1, resources := cost }
                 defense := some 3, keywords := [.bloodDebt] } }
  let wall := fodder "Test hand defender" (some 2)
  let gear : CardDef :=
    { id := ⟨"simulation-graveyard-payment-armor"⟩
      front := { name := "Test equipment defender", types := [.equipment], subtypes := [.chest]
                 defense := some 1 } }
  let (withAttack, id) ← placeInHand (table (attack :: wall :: gear :: paymentCards) 3) payer attack
  let (withFirst, handOne) ← placeInHand withAttack opponent wall
  let (withSecond, handTwo) ← placeInHand withFirst opponent wall
  let (withGear, armor) ← placeCard withSecond opponent .chest gear
  let (grave, [high, low, blank, small]) ← setupGraveyard withGear | none
  let ready := if qualifies then grave else { grave with banishedSixPowerThisTurn := [payer] }
  let order := if qualifies then [small, high, blank, low] else [low, small, blank, high]
  let (pending, _) ← startPayment ready id
  let (paid, events) ← (step 64 pending (sample order)).toOption
  let defending ← resolveAttack paid rider (paidSix pending events)
  let link ← defending.combat.bind CombatChain.activeLink?
  let one ← runActions defending [defend handOne]
  let allowed := (legalActions one).contains (defend handTwo)
  let blocked ← runActions one [defend armor]
  let finished ← finishDamage blocked
  let resolved ← runActions finished passBoth
  let (bonus, dominate, again) := match rider with
    | .power => (if qualifies then 3 else 0, false, false)
    | .dominate => (0, qualifies, false)
    | .goAgain => (0, false, qualifies)
    | .none => (0, false, false)
  let (unfunded, _) ← startPayment (ready.setPool payer { actionPoints := 1 }) id
  let (rolledBack, _) ← (step 64 unfunded (sample order)).toOption
  let (tooFew, _) ← moveRuleObj ready high (.player payer .deck) .top false
  let (tooFew, _) ← moveRuleObj tooFew low (.player payer .deck) .top false
  return (step 64 pending (sample [high, low, blank, blank])).isOk == false &&
    (startPayment tooFew id).isNone && checkPayment paid events order cost &&
    paidSix pending events == qualifies && paid.banishedSixPowerThisTurn.contains payer &&
    rolledBack.zone (.player payer .graveyard) == ready.zone (.player payer .graveyard) &&
    rolledBack.zone (.player payer .banished) == [] && rolledBack.zone .stack == [] &&
    rolledBack.locate id == some (.player payer .hand) &&
    linkHasKeyword defending link .bloodDebt && linkAttackPower defending link == (power + bonus).toNat &&
    linkHasKeyword defending link .dominate == dominate && allowed == !dominate &&
    (runActions one [defend handTwo]).isSome == !dominate &&
    linkHasKeyword defending link .goAgain == again &&
    finished.lifeOf opponent == 30 - (power + bonus - 2) &&
    (resolved.poolOf payer).actionPoints == (if again then 1 else 0)

#guard [6, 5, 4].all fun p => [false, true].all fun q => attackScenario p 3 .power q == some true
#guard [6, 5, 4].all fun p => [false, true].all fun q => attackScenario p 2 .dominate q == some true
#guard [6, 5, 4].all fun p => [false, true].all fun q => attackScenario p 1 .none q == some true
#guard [6, 5, 4].all fun p => [false, true].all fun q => attackScenario p 2 .goAgain q == some true
#guard [7, 6, 5].all fun p => [false, true].all fun q => attackScenario p 2 .none q == some true

private def followUp (name : String) (supertypes : List Supertype := []) (attack : Bool := true) : CardDef :=
  { id := ⟨name⟩
    front := { name, supertypes, types := [.action], subtypes := if attack then [.attack] else []
               power := if attack then some 2 else none, keywords := [.goAgain]
               cost := some { actionPoints := 1 } } }

private def followUpPower (state : GameState) (id : ObjId) : Option (GameState × Nat × Bool) := do
  let defending ← runActions state (play id :: (passBoth ++ passBoth))
  let link ← defending.combat.bind CombatChain.activeLink?
  let finished ← finishDamage defending
  let next ← runActions finished passBoth
  return (next, linkAttackPower defending link, linkHasKeyword defending link .dominate)

-- MON132–MON134 grant a next-attack bonus only when this payment qualifies.
-- MON150–MON152 grant the bonus even with three low-power cards and filter
-- by Brute or Shadow. Build the union of matching names in this fixture's
-- catalog so one native effect is consumed even if an attack matches both.
private def actionScenario (bonus : Int) (qualifiedRider paidHigh : Bool)
    (eligible : List Supertype) : Option Bool := do
  let brute := Supertype.class_ .brute
  let shadow := Supertype.talent .shadow
  let generic := followUp "Test generic attack"
  let nonAttack := followUp "Test Brute Shadow utility" [brute, shadow] false
  let bruteAttack := followUp "Test Brute attack" [brute]
  let shadowAttack := followUp "Test Shadow attack" [shadow]
  let both := followUp "Test Brute Shadow attack" [brute, shadow]
  let selected := followUp "Test chosen attack" eligible
  let nextCards := [generic, nonAttack, bruteAttack, shadowAttack, both, selected]
  let names := (nextCards.filter fun c =>
    c.front.supertypes.contains brute || c.front.supertypes.contains shadow).map (·.front.name)
  let namedFilter := { CardFilter.attackAction with nameIn := names }
  let action : CardDef :=
    { id := ⟨"simulation-three-card-action-payment"⟩
      front := { name := "Test action with graveyard payment", types := [.action], keywords := [.goAgain]
                 cost := some { actionPoints := 1, resources := if qualifiedRider then 2 else 1 }
                 defense := some 3 } }
  let (withAction, id) ← placeInHand (table (action :: (nextCards ++ paymentCards)) 3) payer action
  let (withNonAttack, utility) ← placeInHand withAction payer nonAttack
  let (withGeneric, skip) ← placeInHand withNonAttack payer generic
  let (withNext, first) ← placeInHand withGeneric payer selected
  let (withLater, second) ← placeInHand withNext payer selected
  let (ready, [high, low, blank, small]) ← setupGraveyard withLater | none
  let (pending, layer) ← startPayment ready id
  let order := if paidHigh then [blank, high, low, small] else [low, blank, small, high]
  let (paid, events) ← (step 64 pending (sample order)).toOption
  let info ← paid.layerMeta.get? layer.n
  let grant := if qualifiedRider then
    if paidSix pending events then Effect.seqL
      [.grant (.nextCardPlayed .attackAction) (.addPower (.const bonus)) .thisTurn,
       .grant (.nextCardPlayed .attackAction) (.grantKeyword .dominate) .thisTurn]
    else .nop
    else .grant (.nextCardPlayed namedFilter) (.addPower (.const bonus)) .thisTurn
  let armed := { paid with layerMeta := paid.layerMeta.insert layer.n { info with triggerEffect := some grant } }
  let resolved ← runActions armed passBoth
  let afterUtility ← runActions resolved (play utility :: passBoth)
  let (afterSkip, skippedPower, skippedDominate) ←
    if qualifiedRider then some (afterUtility, 2, false) else followUpPower afterUtility skip
  let (afterFirst, firstPower, firstDominate) ← followUpPower afterSkip first
  let (_, laterPower, laterDominate) ← followUpPower afterFirst second
  let applies := !qualifiedRider || paidHigh
  return checkPayment paid events order (if qualifiedRider then 2 else 1) &&
    paidSix pending events == paidHigh && (resolved.poolOf payer).actionPoints == 1 &&
    skippedPower == 2 && !skippedDominate && firstPower == (2 + if applies then bonus else 0).toNat &&
    firstDominate == (qualifiedRider && paidHigh) && laterPower == 2 && !laterDominate

#guard [3, 2, 1].all fun n => [false, true].all fun q => actionScenario n true q [] == some true
#guard [4, 3, 2].all fun n =>
  [[.class_ .brute], [.talent .shadow], [.class_ .brute, .talent .shadow]].all fun tags =>
    actionScenario n false false tags == some true

end FabTest.MonBruteBanishSimulations

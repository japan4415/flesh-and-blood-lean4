module

import FabTest.EleFusionFixtures
import FabCards.ThroughEle
meta import FabTest.EleFusionFixtures
meta import FabCards.ThroughEle

/-! # Tales of Aria Ice payment and discard choices -/

namespace FabTest.EleIcePaymentSimulations

open Fab FabTest.CruSimulationFixtures FabTest.EleFusionFixtures

private inductive Funds where
  | none | pool | pitch
  deriving BEq

private def board (cards : List CardDef) : GameState :=
  let initial : GameState :=
    { config := GameConfig.ccDuel, cards := ⟨cards⟩, turn := 3, active := some payer
      turnOrder := [payer, opponent], phase := .actionPhase, pending := [.priority payer 0] }
  ((initial.setLife payer 30).setLife opponent 30).setPool payer { resources := 4, actionPoints := 2 }

private def attack (name : String) (power : Int) (resources : Nat := 0) : CardDef :=
  { id := ⟨name⟩
    front := { name, types := [.action], subtypes := [.attack], power := some power, defense := some 2
               cost := some { resources, actionPoints := 1 }, supertypes := [.talent .ice] } }

private def placeFunds (state : GameState) (who : PlayerId) (funds : Funds) (cost : Nat)
    (card : CardDef) : Option (GameState × Option ObjId) := do
  let ready := state.setPool who { state.poolOf who with resources := if funds == .pool then cost else 0 }
  if funds != .pitch then some (ready, none) else
    let (held, id) ← placeInHand ready who card
    some (held, some id)

private def pitching : CardDef :=
  { id := ⟨"simulation-ice-optional-payment-pitch"⟩
    front := { name := "Test blue pitch card for an effect payment", types := [.action], pitch := some 3 } }

private def fodder : CardDef :=
  { id := ⟨"simulation-ice-discard-candidate"⟩
    front := { name := "Test card available for a discard", types := [.action], defense := some 1 } }

private def effectWindow (state : GameState) (who : PlayerId) (source : ObjId) (effect : Effect) :
    Option GameState :=
  ((advance 64 { state with pending := [.run who source false [] [effect]] } []).toOption).map Prod.fst

private def payOrDecline (state : GameState) (who : PlayerId) (source : ObjId) (cost : Nat)
    (accept : Bool) (pitch : Option ObjId) : Option (GameState × Bool) := do
  let amount : AssetCost := { resources := cost }
  let hasPool := (state.poolOf who).canPay amount
  if !hasPool && !canPitchForCost state who amount then return (state, false) else
    let offer ← effectWindow state who source (.may .nop .nop)
    let picked ← runActions offer [⟨.player who, .pickMay accept⟩]
    if !accept then return ({ picked with pending := state.pending }, false) else
      let supplied ← if hasPool then some picked else do
        let id ← pitch
        if !canPitchCard picked who id then none else
          let (withResources, _, _) ← pitchOne picked who id
          some withResources
      let paid ← spendAssetCost supplied who amount
      return ({ paid with pending := state.pending }, true)

private def discardOne (state : GameState) (who : PlayerId) (source : ObjId) (choice : Option ObjId) :
    Option GameState := do
  let discarding ← effectWindow state who source (.prim (.discardChoice .controller .any (.const 1)))
  let finished ← match discarding.pending with
    | .chooseDiscard .. :: _ => do
      let id ← choice
      runActions discarding [⟨.player who, .pickDiscardCard id⟩]
    | _ => some discarding
  return { finished with pending := state.pending }

private def beginAttack (state : GameState) (id : ObjId) : Option GameState :=
  runActions state (⟨.player payer, .playCard id⟩ :: (passBoth ++ passBoth))

private def damage (state : GameState) : Option GameState :=
  runActions state (⟨.player opponent, .defendDone⟩ :: (passBoth ++ passBoth))

private def resolveTrigger (state : GameState) : Option GameState := do
  let [trigger] ← some state.pendingTriggers | none
  runActions state ([⟨.player payer, .pickTriggerStart payer⟩, ⟨.player payer, .pickTrigger trigger.id⟩] ++ passBoth)

private def chooseHero (ready : GameState) (source : ObjId) (target : PlayerId) :
    Option (GameState × ObjId × Bool) := do
  let (announced, _) ← applyFrame ready ⟨.player payer, .playCard source⟩
  let .playPayCost p layer arsenal mode cost :: rest := announced.pending | none
  let declaration := { announced with pending := .choosePlayHero p layer arsenal mode cost :: rest }
  let (paid, events) ← (step 64 declaration ⟨.player payer, .pickHeroTarget target⟩).toOption
  return (paid, layer, events.contains (.targetedHero layer target))

private def resolutionWindow (paid : GameState) : Option GameState := do
  let waiting ← runActions paid [⟨.player payer, .pass⟩]
  (applyFrame waiting ⟨.player opponent, .pass⟩).map Prod.fst

-- ELE148–ELE150 prompt at the hit trigger. Payment can come from the
-- pool or a pitch, and an empty hand still permits the discard branch.
private def frostFang (power : Int) (funds : Funds) (hits accept hasCard : Bool) : Option Bool := do
  let base := attack "Test on-hit payment attack" power 2
  let card := { base with front := { base.front with abilities := [.triggered .onHit false none none { body := .nop }] } }
  let wall := { fodder with
    id := ⟨"simulation-ice-payment-full-block"⟩, front := { fodder.front with defense := some 10 } }
  let (held, source) ← placeInHand (board [card, fodder, pitching, wall]) payer card
  let (funded, pitch) ← placeFunds held opponent funds 2 pitching
  let (withFodder, extra) ← if hasCard then do
    let (state, id) ← placeInHand funded opponent fodder
    some (state, some id)
    else some (funded, none)
  let (ready, block) ← if hits then some (withFodder, none) else do
    let (state, id) ← placeInHand withFodder opponent wall
    some (state, some id)
  let defending ← beginAttack ready source
  let guarded ← runActions defending (block.toList.map fun id => ⟨.player opponent, .defendCard id⟩)
  let hit ← damage guarded
  let link ← hit.combat.bind CombatChain.activeLink?
  let live ← link.attack
  let triggered ← if hits then resolveTrigger hit else some hit
  let (paid, didPay) ← if hits then payOrDecline triggered opponent live 2 accept pitch else some (triggered, false)
  let choice := extra.or pitch
  let discard := hits && !didPay
  let finished ← if discard then discardOne paid opponent live choice else some paid
  let expects := hits && accept && funds != .none
  return link.hit == hits && didPay == expects &&
    hit.pendingTriggers.length == (if hits then 1 else 0) &&
    (finished.zone (.player opponent .pitch)).length == (if expects && funds == .pitch then 1 else 0) &&
    (finished.zone (.player opponent .graveyard)).length == (if discard && choice.isSome then 1 else 0) &&
    (finished.poolOf opponent).resources == (if funds == .pool && !expects then 2 else if expects && funds == .pitch then 1 else 0) &&
    finished.lifeOf opponent == (if hits then 30 - power else 30)

#guard [5, 4, 3].all fun power => [.none, .pool, .pitch].all fun funds =>
  [true, false].all fun hits => [true, false].all fun accept => [true, false].all fun hasCard =>
    frostFang power funds hits accept hasCard == some true

-- ELE169–ELE171 declare either hero. Check that the selected hero pays
-- or discards, including choosing the discard when their hand is empty.
private def wintersBite (cost : Nat) (funds : Funds) (selfTarget accept hasCard : Bool) : Option Bool := do
  let target := if selfTarget then payer else opponent
  let card : CardDef :=
    { id := ⟨"simulation-ice-targeted-discard-spell"⟩
      front := { name := "Test Ice choice targeting either hero", types := [.action], defense := some 2,
                 cost := some { actionPoints := 1 }, keywords := [.goAgain],
                 playEffect := some { body := .nop, targets := [{ kind := .hero }] } } }
  let (held, source) ← placeInHand (board [card, fodder, pitching]) payer card
  let (assets, pitch) ← placeFunds held target funds cost pitching
  let (ready, extra) ← if hasCard then do
      let (state, chosen) ← placeInHand assets target fodder
      some (state, some chosen)
    else some (assets, none)
  let (paid, layer, disclosed) ← chooseHero ready source target
  let resolving ← resolutionWindow paid
  let (resolved, used) ← payOrDecline resolving target layer cost accept pitch
  let discarded ← if used then some resolved else discardOne resolved target layer (extra.or pitch)
  let (finished, _) ← (advance 64 discarded []).toOption
  let expect := funds != .none && accept
  let handGrave := (finished.zone (.player target .graveyard)).filter fun id =>
    (finished.cardDefOf? id).any (·.id != card.id)
  return disclosed && used == expect && (paid.layerMeta.get? layer.n).any (fun info => info.heroTarget == some target) &&
    (finished.poolOf payer).actionPoints == 2 &&
    handGrave.length == (if !expect && (extra.or pitch).isSome then 1 else 0) &&
    (finished.zone (.player target .pitch)).length == (if expect && funds == .pitch then 1 else 0) &&
    (finished.poolOf target).resources ==
      (if funds == .pool && !expect then cost else if funds == .pitch && expect then 3 - cost else 0)

#guard [3, 2, 1].all fun cost => [.none, .pool, .pitch].all fun funds =>
  [true, false].all fun self => [true, false].all fun accept => [true, false].all fun hasCard =>
    wintersBite cost funds self accept hasCard == some true

-- ELE166–ELE168 ask before any attack. Declining makes the next attack
-- Dominate once; the arsenal-only draw is independent of the payment.
private def polar (cost : Nat) (funds : Funds) (arsenal accept : Bool) : Option Bool := do
  let draw := Effect.ifThen .playedFromArsenal (.prim (.draw .controller (.const 1))) .nop
  let spell : CardDef :=
    { id := ⟨"simulation-ice-payment-next-attack"⟩
      front := { name := "Test Ice choice for a future attack", types := [.action], defense := some 2,
                 cost := some { resources := 1, actionPoints := 1 }, keywords := [.goAgain],
                 playEffect := some { body := draw, targets := [{ kind := .opposingHero }] } } }
  let card := attack "Test attack after Ice caster's payment request" 4
  let (held, source) ← placeCard (board [spell, card, fodder, pitching]) payer (if arsenal then .arsenal else .hand) spell
  let (withFirst, first) ← placeInHand held payer card
  let (withSecond, second) ← placeInHand withFirst payer card
  let (withDeck, top) ← placeCard withSecond payer .deck fodder
  let (withFodder, a) ← placeInHand withDeck opponent fodder
  let (withExtra, b) ← placeInHand withFodder opponent fodder
  let (ready, pitch) ← placeFunds withExtra opponent funds cost pitching
  let (paid, layer, disclosed) ← chooseHero ready source opponent
  let staged ← resolutionWindow paid
  let (settled, accepted) ← payOrDecline staged opponent layer cost accept pitch
  let (resolved, _) ← (advance 64 settled []).toOption
  let empowered := if accepted then resolved else
    applyChainLinkMod resolved payer layer [] (.nextAttack .any) (.grantKeyword .dominate) .thisTurn
  let defend ← beginAttack empowered first
  let link ← defend.combat.bind CombatChain.activeLink?
  let blocked ← runActions defend [⟨.player opponent, .defendCard a⟩]
  let dealt ← damage blocked
  let close ← runActions dealt (passBoth ++ passBoth)
  let follow ← beginAttack close second
  let nextLink ← follow.combat.bind CombatChain.activeLink?
  return disclosed && accepted == (funds != .none && accept) && (paid.poolOf payer).resources == 3 &&
    (resolved.poolOf payer).actionPoints == 2 && (resolved.locate top).isNone == arsenal &&
    linkHasKeyword defend link .dominate == !accepted && !linkHasKeyword follow nextLink .dominate &&
    (legalActions blocked).contains ⟨.player opponent, .defendCard b⟩ == accepted

#guard [3, 2, 1].all fun cost => [.none, .pool, .pitch].all fun funds =>
  [true, false].all fun arsenal => [true, false].all fun accept => polar cost funds arsenal accept == some true

-- ELE172 requires the named talent in a completed Fusion. Its item is
-- sacrificed on activation, before either hero makes the payment decision.
private def amulet (talent : Talent) (fused self accept : Bool) (funds : Funds) : Option Bool := do
  let item ← FabCards.throughEleDB.find? ⟨"ELE_172_B"⟩
  let strike := withSingleFusionCost (attack "Test preceding Ice or Earth Fusion" 2) talent
  let witness : CardDef :=
    { id := ⟨"simulation-ice-payment-item-material"⟩
      front := { name := "Test previously disclosed talent", types := [.action], supertypes := [.talent talent] } }
  let hero : CardDef :=
    { id := ⟨"simulation-ice-amulet-hero"⟩, front := { name := "Test targetable hero", types := [.hero] } }
  let (withPayer, payerHero) ← placeCard (board [item, strike, witness, fodder, pitching, hero]) payer .hero hero
  let (withOpponent, rivalHero) ← placeCard withPayer opponent .hero hero
  let (held, id) ← placeInHand withOpponent payer item
  let (withStrike, hit) ← placeInHand held payer strike
  let (ready, proof) ← placeInHand withStrike payer witness
  let permanent ← runActions ready (⟨.player payer, .playCard id⟩ :: passBoth)
  let source ← (permanent.zone (.player payer .permanent)).head?
  let (paid, _) ← playSingleFusion permanent payer hit proof fused
  let defending ← runActions paid (passBoth ++ passBoth)
  let dealt ← damage defending
  let closed ← runActions dealt (passBoth ++ passBoth)
  let target := if self then payer else opponent
  let targetId := if self then payerHero else rivalHero
  let activate : Action := ⟨.player payer, .activateAbility source 0 (some targetId)⟩
  if !(legalActions closed).contains activate then
    return !(fused && talent == .ice) && closed.locate source == some (.player payer .permanent)
  else
    let (supplied, pitch) ← placeFunds closed target funds 2 pitching
    let (actions, chosen) ← placeInHand supplied target fodder
    let triggered ← runActions actions [activate]
    let waiting ← runActions triggered passBoth
    let paidInstead := (legalActions waiting).contains ⟨.player target, .pickMay true⟩ && accept
    let answered ← match waiting.pending with
      | .chooseEffectPayment _ :: _ => runActions waiting [⟨.player target, .pickMay paidInstead⟩]
      | _ => some waiting
    let paid ← match pitch with
      | some id => if paidInstead then runActions answered [⟨.player target, .pitchCard id⟩] else some answered
      | none => some answered
    let result ← match paid.pending with
      | .chooseDiscard .. :: _ => runActions paid [⟨.player target, .pickDiscardCard chosen⟩]
      | _ => some paid
    return fused && talent == .ice && (triggered.locate source).isNone &&
      ((triggered.zone (.player payer .graveyard)).filterMap triggered.cardDefOf?).any (·.id == item.id) &&
      paidInstead == (funds != .none && accept) && (result.locate chosen).isNone == !paidInstead &&
      (result.zone (.player target .pitch)).length == (if funds == .pitch && accept then 1 else 0)

#guard [.earth, .ice].all fun talent => [true, false].all fun fused => [true, false].all fun self =>
  [.none, .pool, .pitch].all fun funds => [true, false].all fun accept =>
    amulet talent fused self accept funds == some true

-- ELE147 accepts queued and live attacks, including weapons with no printed Go Again.
private def blizzard (weapon printed accept queued : Bool) (funds : Funds) : Option Bool := do
  let keywords := if printed then [KeywordInst.goAgain] else []
  let base := attack "Test Ice spell's target attack" 3
  let card := { base with front := { base.front with keywords } }
  let blade : CardDef :=
    { id := ⟨"simulation-ice-spell-weapon-attack"⟩
      front := { name := "Test weapon that can gain Go Again", types := [.weapon], subtypes := [.oneHanded],
                 keywords, power := some 3,
                 abilities := [.activated .action true {} [] none false { body := .prim .weaponAttack }] } }
  let spell ← FabCards.throughEleDB.find? ⟨"ELE_147_B"⟩
  let (armed, weaponId) ← placeCard (board [card, blade, spell, pitching]) payer .weapon blade
  let (held, first) ← placeInHand armed payer card
  let (withSecond, another) ← placeInHand held payer card
  let (withSpell, instant) ← placeInHand withSecond opponent spell
  let (ready, pitch) ← placeFunds withSpell payer funds 2 pitching
  let launch : Action := if weapon then ⟨.player payer, .attackWeapon weaponId⟩ else ⟨.player payer, .playCard first⟩
  let attacking ← runActions ready (launch :: (if queued then [] else passBoth))
  let link := attacking.combat.bind CombatChain.activeLink?
  let live ← if queued then (attacking.zone .stack).head? else link.bind (·.attack)
  let window ← runActions attacking [⟨.player payer, .pass⟩]
  let selecting ← runActions window [⟨.player opponent, .playCard instant⟩]
  let layer ← (selecting.zone .stack).head?
  let (paid, es) ← (step 64 selecting ⟨.player opponent, .pickObjectTarget live⟩).toOption
  let waiting ← runActions paid passBoth.reverse
  let acceptsCost := accept && (legalActions waiting).contains ⟨.player payer, .pickMay true⟩
  let answered ← match waiting.pending with
    | .chooseEffectPayment payment :: _ =>
      if payment.payer != payer then none else runActions waiting [⟨.player payer, .pickMay acceptsCost⟩]
    | _ => some waiting
  let resolved ← if acceptsCost then
    pitch.elim (some answered) (fun id => runActions answered [⟨.player payer, .pitchCard id⟩])
    else some answered
  let stopped := if queued then (resolved.layerMeta.get? live.n).any (·.attackGoAgainForbidden)
    else (resolved.combat.bind CombatChain.activeLink?).any (·.goAgainForbidden)
  let trying := applyChainLinkMod resolved payer live [] (.paidAttack live) (.grantKeyword .goAgain) .thisChainLink
  let defending ← runActions trying (if queued then passBoth ++ passBoth else passBoth)
  let tested ← defending.combat.bind CombatChain.activeLink?
  let dealt ← damage defending
  let closed ← runActions dealt (passBoth ++ passBoth)
  let follow ← beginAttack closed another
  let nextLink ← follow.combat.bind CombatChain.activeLink?
  return es.contains (.targetedAttack layer live) && acceptsCost == (funds != .none && accept) &&
    link.all (fun active => linkHasKeyword attacking active .goAgain == printed) && stopped == !acceptsCost &&
    linkHasKeyword defending tested .goAgain == acceptsCost &&
    linkHasKeyword follow nextLink .goAgain == printed &&
    (closed.poolOf payer).actionPoints == (if acceptsCost then 2 else 1) &&
    dealt.lifeOf opponent == 27

#guard [true, false].all fun weapon => [true, false].all fun printed => [true, false].all fun accept =>
  [true, false].all fun queued => [.none, .pool, .pitch].all fun funds =>
    blizzard weapon printed accept queued funds == some true

-- The tax applies even without Fusion. The hit restriction uses the printed
-- base cost and survives until the hit hero has completed their next turn.
private def frostLock (fused hits : Bool) : Option Bool := do
  let arrow ← FabCards.throughEleDB.find? ⟨"ELE_035_B"⟩
  let bow : CardDef :=
    { id := ⟨"simulation-frost-lock-bow"⟩
      front := { name := "Test Frost Lock bow", types := [.weapon], subtypes := [.bow, .twoHanded] } }
  let ice := attack "Test Ice reveal for Frost Lock" 1
  let wall := { fodder with front := { fodder.front with defense := some 6 } }
  let instant (name : String) (cost : Nat) : CardDef :=
    { id := ⟨name⟩, front := { name, types := [.instant], cost := some { resources := cost }, pitch := some 3 } }
  let zero := instant "Test zero-base-cost card" 0
  let nonzero := instant "Test nonzero-base-cost card" 1
  let xCost := instant "Test X-base-cost card" 0
  let xCost := { xCost with front := { xCost.front with xCostFactor := 1 } }
  let (armed, _) ← placeCard (board [arrow, bow, ice, zero, nonzero, xCost, wall]) payer .weapon bow
  let (loaded, source) ← placeCard armed payer .arsenal arrow
  let (withIce, proof) ← placeInHand loaded payer ice
  let (withZero, free) ← placeInHand withIce opponent zero
  let (withCost, priced) ← placeInHand withZero opponent nonzero
  let (withVariable, variableCostCard) ← placeInHand withCost opponent xCost
  let (ready, defense) ← placeInHand withVariable opponent wall
  let (paid, _) ← playSingleFusion ready payer source proof fused
  let launched ← runActions paid passBoth
  let order : Action := ⟨.player payer, .pickTriggerStart payer⟩
  let picks := launched.pendingTriggers.map fun trigger => Action.mk (.player payer) (.pickTrigger trigger.id)
  let stacked ← runActions launched (order :: picks)
  let powered ← runActions stacked ((List.replicate picks.length passBoth).flatten)
  let defending ← runActions powered passBoth
  let link ← defending.combat.bind CombatChain.activeLink?
  let prepared ← if hits then some defending else runActions defending [⟨.player opponent, .defendCard defense⟩]
  let damaged ← damage prepared
  let suffered ← if fused && hits then resolveTrigger damaged else some damaged
  let locked := fused && hits
  let reply (state : GameState) := { state.setPool opponent { resources := 3 } with pending := [.priority opponent 0] }
  let canPlay (state : GameState) (id : ObjId) :=
    (legalActions (reply state)).contains ⟨.player opponent, .playCard id⟩
  let nextTurn := { suffered.finishTurnEffects with turn := suffered.turn + 1, active := some opponent }
  let finished := nextTurn.finishTurnEffects
  return picks.length == (if fused then 2 else 1) && paymentResourceSurcharge paid opponent == 0 &&
    paymentResourceSurcharge powered opponent == 1 && paymentResourceSurcharge powered payer == 0 &&
    linkAttackPower defending link == (if fused then 4 else 3) &&
    damaged.lifeOf opponent == (if hits then if fused then 26 else 27 else 30) &&
    [free, variableCostCard].all (fun id =>
      canPitchCard suffered opponent id == !locked && canPlay suffered id == !locked) &&
    canPitchCard suffered opponent priced && canPlay suffered priced &&
    canPitchCard nextTurn opponent free == !locked && canPlay nextTurn free == !locked &&
    canPitchCard finished opponent free && canPlay finished free

#guard [true, false].all fun fused => [true, false].all fun hits => frostLock fused hits == some true

end FabTest.EleIcePaymentSimulations

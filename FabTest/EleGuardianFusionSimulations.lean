module

import FabTest.EleFusionFixtures
meta import FabTest.EleFusionFixtures

import FabCards.ELE
meta import FabCards.ELE

/-! # Tales of Aria Guardian Fusion reactions and attacks -/

namespace FabTest.EleGuardianFusionSimulations

open Fab FabTest.CruSimulationFixtures FabTest.EleFusionFixtures

private def board (cards : List CardDef) : GameState :=
  let initial : GameState :=
    { config := GameConfig.ccDuel, cards := ⟨cards⟩, turn := 3, active := some payer
      turnOrder := [payer, opponent], phase := .actionPhase, pending := [.priority payer 0] }
  ((initial.setLife payer 30).setLife opponent 30).setPool payer { resources := 8, actionPoints := 1 }

private def strike (name : String) (power : Int) (cost : Nat) (defense : Int := 3) : CardDef :=
  { id := ⟨name⟩
    front := { name, types := [.action], subtypes := [.attack], power := some power, defense := some defense
               cost := some { resources := cost, actionPoints := 1 } } }

private def material (name : String) (talents : List Talent) : CardDef :=
  { id := ⟨name⟩
    front := { name, types := [.action], supertypes := talents.map Supertype.talent } }

private def frost : CardDef :=
  { id := ⟨"simulation-guardian-fusion-frost"⟩
    front := { name := "Test frost aura", types := [.token], subtypes := [.aura],
               supertypes := [.talent .elemental] } }

private def resolveTrigger (state : GameState) (player : PlayerId) (passes : List Action) :
    Option GameState := do
  let [trigger] ← some state.pendingTriggers | none
  runActions state ([⟨.player player, .pickTriggerStart player⟩, ⟨.player player, .pickTrigger trigger.id⟩] ++ passes)

private def runRule (state : GameState) (player : PlayerId) (source : ObjId) (effects : List Effect) :
    Option (GameState × List Event) :=
  (advance 64 { state with pending := .run player source false [] effects :: state.pending } []).toOption

private def damage (state : GameState) : Option GameState :=
  runActions state (⟨.player opponent, .defendDone⟩ :: (passBoth ++ passBoth))

private def revealed (events : List Event) : List ObjId :=
  events.filterMap fun
    | .revealed player id _ => if player == payer then some id else none
    | _ => none

-- ELE007–ELE012 are defense reactions. Earth increases the defense of the
-- reaction itself. The Ice branch offers the attacker payment before discarding.
private def reactionScenario (defense : Int) (timber fused accept funded : Bool) : Option Bool := do
  let bonus := Effect.ifThen .additionalCostPaid
    (.grant .self_ (.addDefense (.const 2)) .thisChainLink) .nop
  let card : CardDef :=
    { id := ⟨"simulation-talent-reveal-defense"⟩
      front := { name := "Test defense reaction with Fusion", types := [.defenseReaction],
                 defense := some defense, cost := some { resources := 2 },
                 playEffect := some { body := if timber then bonus else .nop } } }
  let talent := if timber then Talent.earth else .ice
  let revealCard := material "Test eligible Fusion material" [talent]
  let wrongCard := material "Test mismatched Fusion material" [.lightning]
  let foe := strike "Test incoming Fusion reaction attack" 9 0
  let ready := ((board [card, revealCard, wrongCard, foe]).setPool payer { resources := 2 }).setPool
    opponent { resources := if funded then 2 else 0, actionPoints := 1 }
  let (held, source) ← placeInHand { ready with active := some opponent, pending := [.priority opponent 0] } payer card
  let (withReveal, good) ← placeInHand held payer revealCard
  let (withWrong, bad) ← placeInHand withReveal payer wrongCard
  let (withThreat, attack) ← placeInHand withWrong opponent foe
  let (setup, discarded) ← placeInHand withThreat opponent foe
  let rival := passBoth.reverse
  let defending ← runActions setup (⟨.player opponent, .playCard attack⟩ :: (rival ++ rival))
  let reactions ← runActions defending (⟨.player payer, .defendDone⟩ :: rival ++ [⟨.player opponent, .pass⟩])
  let types := [Supertype.talent talent]
  let (paid, events) ← playWithFusion reactions payer source types true (if fused then [good] else [])
  let paidId ← (paid.zone .stack).head?
  let inChain ← runActions paid passBoth
  let pays := fused && !timber && funded && accept
  let asks := fused && !timber && funded
  let (offered, _) ← if asks then runRule inChain opponent paidId [.may .nop .nop] else some (inChain, [])
  let choice ← if asks then runActions offered [⟨.player opponent, .pickMay accept⟩] else some offered
  let ramp ← if pays then spendAssetCost choice opponent { resources := 2 } else some choice
  let mustDiscard := fused && !timber && !pays
  let (taxed, discardEvents) ← if mustDiscard then
      runRule ramp opponent paidId [.prim (.discardChoice .controller .any (.const 1))]
    else some (ramp, [])
  let hit ← runActions taxed rival
  let current ← hit.combat.bind CombatChain.activeLink?
  let extra := if timber && fused then 2 else 0
  return (playWithFusion reactions payer source types true [bad]).isNone &&
    (playWithFusion reactions payer source types true [discarded]).isNone &&
    (playWithFusion reactions payer source types true [good, good]).isNone &&
    revealed events == (if fused then [good] else []) &&
    ((paid.layerMeta.get? paidId.n).any (·.additionalCostPaid)) == fused &&
    paid.locate good == some (.player payer .hand) &&
    (paid.poolOf payer).resources == 0 &&
    ((taxed.locate discarded).isNone == mustDiscard) &&
    discardEvents.any (fun | .discarded player _ => player == opponent | _ => false) == mustDiscard &&
    (taxed.poolOf opponent).resources == (if funded && !pays then 2 else 0) &&
    linkTotalDefense hit current == (defense + extra).toNat &&
    hit.lifeOf payer == 21 + defense + extra

#guard [4, 3, 2].all fun defense =>
  [true, false].all fun fused => [true, false].all fun accept => [true, false].all fun funded =>
    reactionScenario defense false fused accept funded == some true
#guard [6, 5, 4].all fun defense =>
  [true, false].all fun fused => reactionScenario defense true fused true true == some true

private inductive Rider where
  | slow | dominate | mulch | frost
  deriving BEq

private def laterAttack (state : GameState) (opening : ObjId) :
    Option (GameState × Nat) := do
  let rival := passBoth.reverse
  let staged ← runActions state (⟨.player opponent, .playCard opening⟩ :: (rival ++ rival))
  let link ← staged.combat.bind CombatChain.activeLink?
  let hit ← runActions staged (⟨.player payer, .defendDone⟩ :: (rival ++ rival))
  let resolved ← runActions hit rival
  return (resolved, linkAttackPower staged link)

-- ELE013–ELE024 use the actual Fusion payment and distinguish hitting,
-- declaring defense, and expiry of a next-turn modifier.
private def attackScenario (power : Int) (cost : Nat) (rider : Rider) (fused hit : Bool) :
    Option Bool := do
  let ice := rider == .frost || rider == .dominate
  let materialCard := material "Test required Fusion card" [if ice then .ice else .earth]
  let defense := strike "Test wall for Fusion attack" 1 0 (if hit then 1 else 12)
  let marker := strike "Test arsenal card or follow-up" 3 0
  let base := strike "Test Guardian Fusion attack" power cost
  let builtIn : Effect := .ifThen .additionalCostPaid
    (.grant .self_ (.grantKeyword .dominate) .thisChainLink) .nop
  let playEffect := if rider == .dominate then some { body := builtIn } else none
  let attack := { base with front := { base.front with playEffect } }
  let (held, source) ← placeInHand (board [attack, materialCard, defense, marker, frost]) payer attack
  let (withReveal, id) ← placeInHand held payer materialCard
  let (withWall, wall) ← placeInHand withReveal opponent defense
  let (withAnother, another) ← placeInHand withWall opponent marker
  let (withDeck, priorTop) ← placeCard withAnother opponent .deck defense
  let (ready, arsenal) ← placeCard withDeck opponent .arsenal marker
  let (paid, events) ← playWithFusion ready payer source [Supertype.talent (if ice then .ice else .earth)]
    true (if fused then [id] else [])
  let layer ← (paid.zone .stack).head?
  let info ← paid.layerMeta.get? layer.n
  let onHit := match rider with
    | .slow => Effect.grant (.firstAttackNextTurn .defendingHero) (.addPower (.const (-2))) .untilEndOfNextTurn
    | .mulch => .prim (.moveCard (.declared arsenal) .deck .bottom false)
    | .frost => .prim (.createToken .defendingHero frost.id 1)
    | .dominate => .nop
  let granted := if fused && rider != .dominate then [.triggered .onHit false none none { body := onHit }] else []
  let staged := { paid with layerMeta := paid.layerMeta.insert layer.n { info with attackAbilities := granted } }
  let defending ← runActions staged (passBoth ++ passBoth)
  let link ← defending.combat.bind CombatChain.activeLink?
  let blocked ← runActions defending [⟨.player opponent, .defendCard wall⟩]
  let dealt ← damage blocked
  let triggered := fused && hit && rider != .dominate
  let result ← if triggered then resolveTrigger dealt payer passBoth else some dealt
  let closed ← runActions result (passBoth ++ passBoth)
  let (withFirst, first) ← placeInHand closed opponent marker
  let (withSecond, second) ← placeInHand withFirst opponent marker
  let next := withSecond.setPool opponent {}
  let initialNext := { next with
    turn := next.turn + 1, active := some opponent, phase := .startPhase
    pending := [.startPhaseWork opponent, .actionPhaseStart opponent] }
  let (nextPhase, _) ← (advance 64 initialNext []).toOption
  let withTwo := nextPhase.setPool opponent { actionPoints := 2 }
  let (once, firstPower) ← laterAttack withTwo first
  let (_, secondPower) ← laterAttack once second
  let dominate := fused && rider == .dominate
  let expectMulch := triggered && rider == .mulch
  let expectFrost := triggered && rider == .frost
  return revealed events == (if fused then [id] else []) && paid.locate id == some (.player payer .hand) &&
    (paid.poolOf payer).resources == 8 - cost && info.additionalCostPaid == fused &&
    link.additionalCostPaid == fused && linkHasKeyword defending link .dominate == dominate &&
    (legalActions blocked).contains ⟨.player opponent, .defendCard another⟩ == !dominate &&
    dealt.lifeOf opponent == (if hit then 31 - power else 30) &&
    dealt.pendingTriggers.length == (if triggered then 1 else 0) &&
    (closed.locate arsenal).isNone == expectMulch &&
    (closed.zone (.player opponent .deck)).head? == some priorTop &&
    (closed.zone (.player opponent .deck)).length == (if expectMulch then 2 else 1) &&
    (closed.zone (.player opponent .permanent)).length == (if expectFrost then 1 else 0) &&
    firstPower == (if triggered && rider == .slow then 1 else 3) && secondPower == 3

#guard [7, 6, 5].all fun power => [true, false].all fun fuse => [true, false].all fun hit =>
  attackScenario power 3 .slow fuse hit == some true
#guard [10, 9, 8].all fun power => [true, false].all fun fuse => [true, false].all fun hit =>
  attackScenario power 6 .dominate fuse hit == some true
#guard [8, 7, 6].all fun power => [true, false].all fun fuse => [true, false].all fun hit =>
  attackScenario power 4 .mulch fuse hit == some true
#guard [7, 6, 5].all fun power => [true, false].all fun fuse => [true, false].all fun hit =>
  attackScenario power 3 .frost fuse hit == some true


-- ELE004 distinguishes defense declarations from ordinary paid activations
-- and carries its hit effect through the target's next turn.
private def endlessScenario (fused hit reaction : Bool) : Option Bool := do
  let card := FabCards.ELE.ELE_004_R
  let token := { frost with id := FabCards.ELE.ELE_111.id }
  let ice := material "Test Ice Fusion input" [.ice]
  let wall := strike "Test Endless Winter defender" 1 0 (if hit then 2 else 4)
  let gear (name : String) (slot : Subtype) : CardDef :=
    { id := ⟨name⟩
      front := { name, types := [.equipment], subtypes := [slot], defense := some 1
                 abilities := [.activated .instant true {} [] none false { body := .nop }] } }
  let arms := gear "Test first opposing activation" .arms
  let boots := gear "Test second opposing activation" .legs
  let reply : CardDef :=
    { id := ⟨"simulation-endless-winter-reaction"⟩
      front := { name := "Test Endless Winter defense reaction", types := [.defenseReaction],
                 defense := some 0, cost := some {} } }
  let instant : CardDef :=
    { id := ⟨"simulation-endless-winter-instant"⟩
      front := { name := "Test Endless Winter ordinary play", types := [.instant], cost := some {} } }
  let sword : CardDef :=
    { id := ⟨"simulation-endless-winter-weapon"⟩
      front := { name := "Test Endless Winter weapon attack", types := [.weapon], subtypes := [.oneHanded],
                 power := some 2, abilities := [.activated .action true {} [] none false { body := .prim .weaponAttack }] } }
  let (held, id) ← placeInHand (board [card, ice, wall, token, arms, boots, reply, instant, sword]) payer card
  let (withIce, proof) ← placeInHand held payer ice
  let (withShield, one) ← placeInHand withIce opponent wall
  let (withSecond, two) ← placeInHand withShield opponent wall
  let (withArms, gauntlet) ← placeCard withSecond opponent .arms arms
  let (withBoots, feet) ← placeCard withArms opponent .legs boots
  let (withWeapon, weapon) ← placeCard withBoots opponent .weapon sword
  let (withReply, response) ← placeInHand withWeapon opponent reply
  let (ready, ordinary) ← placeInHand withReply opponent instant
  let (paid, es) ← playSingleFusion ready payer id proof fused
  let defending ← runActions paid (passBoth ++ passBoth)
  let declared ← runActions defending [⟨.player opponent, .defendCard one⟩,
    ⟨.player opponent, .defendCard two⟩, ⟨.player opponent, .defendDone⟩]
  let choose : Action := ⟨.player payer, .pickTriggerStart payer⟩
  let picks := declared.pendingTriggers.map fun trigger => Action.mk (.player payer) (.pickTrigger trigger.id)
  let prepared ← if fused then runActions declared (choose :: (picks ++ passBoth ++ passBoth))
    else some declared
  let (reacted, reactionTriggers) ← if reaction then do
      let played ← runActions prepared (passBoth ++
        [⟨.player payer, .pass⟩, ⟨.player opponent, .playCard response⟩] ++ passBoth.reverse)
      let finished ← if fused then resolveTrigger played payer passBoth else some played
      some (finished, played.pendingTriggers.length)
    else some (prepared, 0)
  let dealt ← runActions reacted (if reaction then passBoth else passBoth ++ passBoth)
  let watched ← if hit then resolveTrigger dealt payer passBoth else some dealt
  let resolved ← runActions watched (passBoth ++ passBoth)
  let active ← dealt.combat.bind CombatChain.activeLink?
  let nextTime := resolved.turn + 1
  let afterTurn := { resolved with
    turn := nextTime, active := some opponent, phase := .actionPhase
    pending := [.priority opponent 0], activatedThisTurn := [] }
  let observe (state : GameState) (id : ObjId) (qualifies : Bool) : Option GameState := do
    let waiting ← runActions state [⟨.player opponent, .activateAbility id 0 none⟩]
    let applied ← if qualifies then do
        let [trigger] ← some waiting.pendingTriggers | none
        runActions waiting ([⟨.player opponent, .pickTriggerStart payer⟩,
          ⟨.player payer, .pickTrigger trigger.id⟩] ++ passBoth.reverse)
      else if waiting.pendingTriggers.isEmpty then some waiting else none
    runActions applied passBoth.reverse
  let played ← runActions afterTurn [⟨.player opponent, .playCard ordinary⟩]
  let ordinaryResolved ← runActions played passBoth.reverse
  let oneMore ← observe ordinaryResolved gauntlet hit
  let both ← observe oneMore feet hit
  let swung ← runActions (both.setPool opponent { actionPoints := 1 })
    [⟨.player opponent, .attackWeapon weapon⟩]
  let (clean, _) ← microStep { both with pending := [.endTurnCleanup opponent] }
  let following := { clean with phase := .actionPhase, active := some opponent, pending := [.priority opponent 0] }
  let expired ← observe following gauntlet false
  let total := fun state : GameState => (state.zone (.player opponent .permanent)).length
  return revealed es == (if fused then [proof] else []) &&
    picks.length == (if fused then 2 else 0) && total prepared == (if fused then 2 else 0) &&
    reactionTriggers == (if fused && reaction then 1 else 0) && total reacted == total prepared + reactionTriggers &&
    active.hit == hit && dealt.lifeOf opponent == (if hit then 26 else 30) &&
    played.pendingTriggers.isEmpty && swung.pendingTriggers.length == (if hit then 1 else 0) &&
    total oneMore == total reacted + (if hit then 1 else 0) &&
    total both == total reacted + (if hit then 2 else 0) &&
    total expired == total both && (expired.zone (.player payer .permanent)).isEmpty

#guard [true, false].all fun fused => [true, false].all fun hit =>
  [true, false].all fun reaction => endlessScenario fused hit reaction == some true

private inductive DualChoice where
  | decline | separate | dual | iceOnly
  deriving BEq

-- ELE005 recognizes one card with both required talents, as well as two
-- cards. On a hit the chance frame selects the two cards before ordering them.
private def oakenScenario (choice : DualChoice) (hit swap : Bool) : Option Bool := do
  let card := FabCards.ELE.ELE_005_R
  let earth := material "Test Earth-only material" [.earth]
  let ice := material "Test Ice-only material" [.ice]
  let dual := material "Test dual talent material" [.earth, .ice]
  let wall := strike "Test dual-Fusion defender" 1 0 (if hit then 2 else 10)
  let marker := strike "Test retained random card" 2 0
  let (held, source) ← placeInHand (board [card, earth, ice, dual, wall, marker]) payer card
  let (withEarth, e) ← placeInHand held payer earth
  let (withIce, i) ← placeInHand withEarth payer ice
  let (withDual, both) ← placeInHand withIce payer dual
  let (withDeck, top) ← placeCard withDual opponent .deck dual
  let (withWall, blocks) ← placeInHand withDeck opponent wall
  let (withFirst, first) ← placeInHand withWall opponent earth
  let (withSecond, second) ← placeInHand withFirst opponent ice
  let (ready, stays) ← placeInHand withSecond opponent marker
  let choices := match choice with
    | .decline => []
    | .separate => [e, i]
    | .dual => [both]
    | .iceOnly => [i]
  let chooseCard p id : Action := ⟨.player p, .pickShuffleCard (some id)⟩
  let confirm p : Action := ⟨.player p, .pickShuffleCard none⟩
  let declaring ← runActions ready [⟨.player payer, .playCard source⟩,
    ⟨.player payer, .pickMay (!choices.isEmpty)⟩]
  let selected ← runActions declaring (choices.map (chooseCard payer))
  if choice == .iceOnly then return !(legalActions selected).contains (confirm payer)
  let fused := !choices.isEmpty
  let (paid, events) ← if fused then (step 64 selected (confirm payer)).toOption else some (selected, [])
  let defending ← runActions paid (passBoth ++ passBoth)
  let actual ← defending.combat.bind CombatChain.activeLink?
  let blocked ← runActions defending [⟨.player opponent, .defendCard blocks⟩]
  let dealt ← damage blocked
  let onHit := fused && hit
  let hand := Zone.player opponent .hand
  let order := [second, first, stays]
  let shaking ← if onHit then do
    let [trigger] := dealt.pendingTriggers | none
    runActions dealt ([⟨.player payer, .pickTriggerStart payer⟩, ⟨.player payer, .pickTrigger trigger.id⟩] ++ passBoth)
    else some dealt
  let invalid := (step 64 shaking ⟨.chance, .shuffleOrder [first, first, stays]⟩).isOk
  let sampled ← if onHit then runActions shaking [⟨.chance, .shuffleOrder order⟩] else some dealt
  let available := legalActions sampled
  let taken := if swap then [first, second] else [second, first]
  let finished ← if onHit then runActions sampled (taken.map (chooseCard opponent) ++ [confirm opponent])
    else some sampled
  let deck := finished.zone (.player opponent .deck)
  let bottom := ((deck.drop 1).filterMap finished.cardDefOf?).map (·.id)
  return revealed events == choices && [e, i, both].all (paid.zone (.player payer .hand)).contains &&
    linkAttackPower defending actual == (card.front.power.getD 0).toNat + (if fused then 2 else 0) &&
    linkHasKeyword defending actual .dominate == fused &&
    (legalActions blocked).contains ⟨.player opponent, .defendCard stays⟩ == !fused && !invalid &&
    (!onHit || !available.contains (chooseCard opponent stays)) &&
    deck.head? == some top &&
    bottom == (if onHit then (if swap then [earth.id, ice.id] else [ice.id, earth.id]) else []) &&
    (finished.zone hand).length == (if onHit then 1 else 3) && (finished.zone hand).contains stays

#guard [.decline, .separate, .dual, .iceOnly].all fun choice =>
  [true, false].all fun hit => [true, false].all fun swap => oakenScenario choice hit swap == some true

-- ELE006 uses the live life difference and includes Seismic Surges already
-- controlled at resolution when it searches the deck.
private def awakeningScenario (life : Int) (fused takeCard : Bool) : Option Bool := do
  let instant := FabCards.ELE.ELE_006_B
  let earth := material "Test Earth reveal for instant" [.earth]
  let surge := FabCards.WTR.WTR_075
  let amount := (30 - life).toNat * if fused then 2 else 1
  let limit := amount + 1
  let atLimit := strike "Test maximum Guardian attack" 5 limit
  let attack := { atLimit with front := { atLimit.front with supertypes := [.class_ .guardian] } }
  let tooLarge := strike "Test above-cost Guardian attack" 5 (limit + 1)
  let expensive := { tooLarge with front := { tooLarge.front with supertypes := [.class_ .guardian] } }
  let ordinary := strike "Test below-cost other class" 5 0
  let initial := (board [instant, earth, surge, attack, expensive, ordinary]).setLife payer (life - 1)
  let (held, source) ← placeInHand initial payer instant
  let (withReveal, e) ← placeInHand held payer earth
  let (withToken, prior) ← placeCard withReveal payer .permanent surge
  let (withOpponent, _) ← placeCard withToken opponent .permanent surge
  let (withCandidate, chosen) ← placeCard withOpponent payer .deck attack
  let (withLarge, larger) ← placeCard withCandidate payer .deck expensive
  let (ready, wrongClass) ← placeCard withLarge payer .deck ordinary
  let (paid, es) ← playSingleFusion ready payer source e fused
  let [layer] ← some (paid.zone .stack) | none
  let info ← paid.layerMeta.get? layer.n
  let picking ← runActions (paid.setLife payer life) passBoth
  let count := (picking.zone (.player payer .permanent)).length
  let pick (card : Option ObjId) : Action := ⟨.player payer, .pickShuffleCard card⟩
  let selected ← runActions picking ((if takeCard then [pick (some chosen)] else []) ++ [pick none])
  let shuffled ← runActions selected [⟨.chance, .shuffleOrder (selected.zone (.player payer .deck)).reverse⟩]
  return revealed es == (if fused then [e] else []) && info.additionalCostPaid == fused &&
    picking.locate prior == some (.player payer .permanent) &&
    count == limit && (picking.zone (.player opponent .permanent)).length == 1 &&
    (legalActions picking).contains (pick (some chosen)) &&
    !(legalActions picking).contains (pick (some larger)) && !(legalActions picking).contains (pick (some wrongClass)) &&
    (shuffled.poolOf payer).resources == 6 && (shuffled.poolOf payer).actionPoints == 1 &&
    (shuffled.zone (.player payer .hand)).length == (if takeCard then 2 else 1) &&
    (shuffled.zone (.player payer .deck)).length == (if takeCard then 2 else 3)

#guard [28, 30, 31].all fun life => [true, false].all fun fused =>
  [true, false].all fun takeCard => awakeningScenario life fused takeCard == some true

private def awakeningMultiplayer (choice : Nat) : Option Bool := do
  let card := FabCards.ELE.ELE_006_B
  let surge := FabCards.WTR.WTR_075
  let third : PlayerId := ⟨2⟩
  let seats := [payer, opponent, third]
  let base := board [card, surge]
  let initial := { base with config := { format := .upf, mode := .upf 3 }, turnOrder := seats }
  let ready := ((initial.setLife payer 20).setLife opponent 23).setLife third 25
  let (held, id) ← placeInHand ready payer card
  let passes := seats.map fun player => Action.mk (.player player) .pass
  let choosing ← runActions held (⟨.player payer, .playCard id⟩ :: passes)
  let pick := fun index => Action.mk (.player payer) (.pickMode index)
  let finished ← runActions choosing [pick choice]
  return (legalActions choosing).contains (pick 0) && (legalActions choosing).contains (pick 1) &&
    !(legalActions choosing).contains (pick 2) &&
    (finished.zone (.player payer .permanent)).length == (if choice == 0 then 3 else 5)

#guard [0, 1].all fun choice => awakeningMultiplayer choice == some true

end FabTest.EleGuardianFusionSimulations

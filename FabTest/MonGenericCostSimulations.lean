module

import FabTest.CruSimulationFixtures
meta import FabTest.CruSimulationFixtures

/-! # Monarch generic action costs, history, and modal effects -/

namespace FabTest.MonGenericCostSimulations

open Fab FabTest.CruSimulationFixtures

private def table (cards : List CardDef) (resources : Nat := 5) (points : Nat := 1) : GameState :=
  let initial : GameState :=
    { config := GameConfig.ccDuel, cards := ⟨cards⟩, turn := 3, active := some payer
      turnOrder := [payer, opponent], phase := .actionPhase, pending := [.priority payer 0] }
  ((initial.setLife payer 30).setLife opponent 30).setPool payer { resources, actionPoints := points }

private def play (id : ObjId) : Action := ⟨.player payer, .playCard id⟩

private def strike (name : String) (power : Int) (cost : Nat) : CardDef :=
  { id := ⟨name⟩
    front := { name, types := [.action], subtypes := [.attack], power := some power, defense := some 2
               cost := some { actionPoints := 1, resources := cost } } }

private def damage (state : GameState) : Option GameState :=
  runActions state (⟨.player opponent, .defendDone⟩ :: (passBoth ++ passBoth))

private def armAttack (paid : GameState) (mod : Option ContinuousMod) : Option GameState := do
  let attacking ← runActions paid passBoth
  let active ← attacking.combat.bind CombatChain.activeLink?
  let source ← active.attack
  let armed := (mod.map fun effect =>
    applyChainLinkMod attacking payer source [] (.obj .currentAttack) effect .thisChainLink).getD attacking
  runActions armed passBoth

-- MON251–MON253 put a chosen hand card on top during payment and grant Go
-- Again only if the optional move occurred.
private def seekScenario (power : Int) (accept : Bool) : Option Bool := do
  let attack := strike "Test optional top-deck attack" power 0
  let chosen := strike "Test selected hand payment" 1 0
  let ordinary := strike "Test existing top card" 2 0
  let (withAttack, source) ← placeInHand (table [attack, chosen, ordinary]) payer attack
  let (withChoice, handCard) ← placeInHand withAttack payer chosen
  let (ready, previousTop) ← placeCard withChoice payer .deck ordinary
  let (announced, _) ← applyFrame ready (play source)
  let choose : Action := ⟨.player payer, .handToDeckPick handCard⟩
  let staged := { announced with pending := .chooseHandToDeck payer .top :: announced.pending }
  let (paid, es) ← if accept then (step 64 staged choose).toOption else (advance 64 announced []).toOption
  let moved := es.any fun
    | .moved old _ (.player owner .hand) (.player dst .deck) =>
      old == handCard && owner == payer && dst == payer
    | _ => false
  let defending ← armAttack paid (if moved then some (.grantKeyword .goAgain) else none)
  let link ← defending.combat.bind CombatChain.activeLink?
  let hit ← damage defending
  let finished ← runActions hit passBoth
  let deck := paid.zone (.player payer .deck)
  return moved == accept && linkHasKeyword defending link .goAgain == accept &&
    !(legalActions staged).contains ⟨.player payer, .handToDeckPick previousTop⟩ &&
    deck.length == (if accept then 2 else 1) && deck.getLast? == some previousTop &&
    (!accept || (deck.head?.bind paid.cardDefOf?).any (·.id == chosen.id)) &&
    hit.lifeOf opponent == 30 - power &&
    (finished.poolOf payer).actionPoints == (if accept then 1 else 0)

#guard [4, 3, 2].all fun power => [true, false].all fun accept =>
  seekScenario power accept == some true

-- MON254–MON256 check any move to the payer's banished zone, including a
-- low-power card now back in another zone. An opponent's move does not count.
private def tremorScenario (power : Int) (own current : Bool) : Option Bool := do
  let attack := strike "Test banishment-history attack" power 1
  let marker := strike "Test low-power banished card" 1 0
  let owner := if own then payer else opponent
  let (withAttack, source) ← placeInHand (table [attack, marker]) payer attack
  let (ready, candidate) ← placeCard withAttack owner .graveyard marker
  let (banished, id, es) ← banishOne ready candidate false
  let (returned, _) ← moveRuleObj banished id (.player owner .deck)
  let historyTurn := returned.turn
  let playing := if current then returned else { returned with turn := historyTurn + 2 }
  let paid ← runActions playing [play source]
  let qualifies := paid.turn == historyTurn && es.any fun
    | .moved _ _ _ (.player player .banished) => player == payer
    | _ => false
  let defending ← armAttack paid (if qualifies then some (.addPower (.const 2)) else none)
  let link ← defending.combat.bind CombatChain.activeLink?
  let hit ← damage defending
  return qualifies == (own && current) && (returned.zone (.player owner .banished)).isEmpty &&
    linkAttackPower defending link == (power + if own && current then 2 else 0).toNat &&
    hit.lifeOf opponent == 30 - power - (if own && current then 2 else 0) &&
    (paid.poolOf payer).resources == 4

#guard [4, 3, 2].all fun power => [true, false].all fun own => [true, false].all fun current =>
  tremorScenario power own current == some true

-- MON257–MON259 substitute a hand card on top of the deck for the resource
-- payment. This does not waive reaction timing or the ordinary cost on decline.
private def riseScenario (defense : Int) (alternate funded : Bool) : Option Bool := do
  let reaction : CardDef :=
    { id := ⟨"simulation-hand-paid-defense-reaction"⟩
      front := { name := "Test alternate-payment reaction", types := [.defenseReaction],
                 defense := some defense, cost := some { resources := 2 },
                 playEffect := some { handCardInsteadOfResources := true } } }
  let marker := strike "Test alternate hand payment" 1 0
  let threat := strike "Test attack into reaction" 6 0
  let initial := (table [reaction, marker, threat] (if funded then 2 else 0) 0).setPool opponent { actionPoints := 1 }
  let (withReaction, source) ← placeInHand initial payer reaction
  let (withHand, chosen) ← placeInHand withReaction payer marker
  let (withDeck, top) ← placeCard withHand payer .deck threat
  let (ready, sourceAttack) ← placeInHand { withDeck with active := some opponent, pending := [.priority opponent 0] }
    opponent threat
  let rival := passBoth.reverse
  let defending ← runActions ready (⟨.player opponent, .playCard sourceAttack⟩ :: (rival ++ rival))
  let reactions ← runActions defending (⟨.player payer, .defendDone⟩ :: rival ++ [⟨.player opponent, .pass⟩])
  let announced ← runActions reactions [play source]
  let deciding ← runActions announced [⟨.player payer, .pickMay alternate⟩]
  let paid ← if alternate then runActions deciding [⟨.player payer, .pickHandCostCard chosen⟩] else some deciding
  let applicable := alternate || funded
  let afterLayer ← if applicable then runActions paid passBoth else some paid
  let hit ← runActions afterLayer (if applicable then rival else [⟨.player payer, .pass⟩])
  let remaining := if alternate && funded then 2 else 0
  let deck := paid.zone (.player payer .deck)
  return !(legalActions ready).contains (play source) &&
    (paid.poolOf payer).resources == remaining && deck.getLast? == some top &&
    deck.length == (if alternate then 2 else 1) &&
    (!alternate || (deck.head?.bind paid.cardDefOf?).any (·.id == marker.id)) &&
    ((paid.locate source) == some (.player payer .hand)) == !applicable &&
    hit.lifeOf payer == 24 + (if applicable then defense else 0)

#guard [4, 3, 2].all fun defense => [true, false].all fun alt => [true, false].all fun funded =>
  riseScenario defense alt funded == some true

-- MON260–MON262 choose one mode during announcement, skip an attack above
-- the printed cost cap, and consume the selected reward on the next match.
private def captainsScenario (cap : Nat) (powerMode : Bool) : Option Bool := do
  let filter := { CardFilter.attackAction with maxCost := some cap }
  let power := Effect.grant (.nextCardPlayed filter) (.addPower (.const 2)) .thisTurn
  let again := Effect.grant (.nextCardPlayed filter) (.grantKeyword .goAgain) .thisTurn
  let options : EffectDef := { modes := [{ body := power }, { body := again }] }
  let call : CardDef :=
    { id := ⟨"simulation-mode-based-next-attack"⟩
      front := { name := "Test two-mode action", types := [.action], keywords := [.goAgain]
                 cost := some { actionPoints := 1 }, defense := some 2, playEffect := some options } }
  let skip := strike "Test above-cap attack" 2 (cap + 1)
  let over := strike "Test matching cap attack" 3 cap
  let (withCall, source) ← placeInHand (table [call, skip, over] 8 3) payer call
  let (withSkip, high) ← placeInHand withCall payer skip
  let (withTarget, first) ← placeInHand withSkip payer over
  let (ready, second) ← placeInHand withTarget payer over
  let deciding ← runActions ready [play source]
  let selection : Action := ⟨.player payer, .pickMode (if powerMode then 0 else 1)⟩
  let resolved ← runActions deciding (selection :: passBoth)
  let observe (state : GameState) (id : ObjId) : Option (GameState × Nat × Bool) := do
    let paid ← runActions state [play id]
    let defending ← armAttack paid none
    let link ← defending.combat.bind CombatChain.activeLink?
    let hit ← damage defending
    let complete ← runActions hit passBoth
    return (complete, linkAttackPower defending link, linkHasKeyword defending link .goAgain)
  let (unchanged, highPower, highAgain) ← observe resolved high
  let (rewarded, firstPower, firstAgain) ← observe unchanged first
  let (done, laterPower, laterAgain) ← observe rewarded second
  return !(legalActions deciding).contains ⟨.player payer, .pickMode 2⟩ &&
    (resolved.poolOf payer).actionPoints == 3 &&
    highPower == 2 && !highAgain && firstPower == (if powerMode then 5 else 3) &&
    firstAgain == !powerMode && laterPower == 3 && !laterAgain &&
    done.lifeOf opponent == (if powerMode then 20 else 22)

#guard [2, 1, 0].all fun cap => [true, false].all fun mode =>
  captainsScenario cap mode == some true

end FabTest.MonGenericCostSimulations

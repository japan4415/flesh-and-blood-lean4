module

import FabTest.CruSimulationFixtures
meta import FabTest.CruSimulationFixtures

/-! # Tales of Aria dual-talent Pulse cards -/

namespace FabTest.ElePulseSimulations

open Fab FabTest.CruSimulationFixtures

private def board (cards : List CardDef) : GameState :=
  let initial : GameState :=
    { config := GameConfig.ccDuel, cards := ⟨cards⟩, turn := 3, active := some payer
      turnOrder := [payer, opponent], phase := .actionPhase, pending := [.priority payer 0] }
  ((initial.setLife payer 30).setLife opponent 30).setPool payer { resources := 4, actionPoints := 3 }

private def attack (name : String) (talent : Talent) : CardDef :=
  { id := ⟨name⟩
    front := { name, types := [.action], subtypes := [.attack], power := some 2, defense := some 2,
               supertypes := [.talent talent], cost := some { actionPoints := 1 } } }

-- ELE112 waits for a legal talent, applies once to a weapon or card,
-- and expires at the end of the turn if it was never consumed.
private def volthaven (talent : Talent) (weapon firstTurn : Bool) : Option Bool := do
  let eligible := attack "Test matching talent attack" talent
  let skipped := attack "Test nonmatching Earth attack" .earth
  let blade : CardDef :=
    { id := ⟨"simulation-pulse-qualifying-weapon"⟩
      front := { name := "Test matching talent weapon", types := [.weapon], subtypes := [.oneHanded],
                 supertypes := [.talent talent], power := some 2,
                 abilities := [.activated .action true {} [] none false { body := .prim .weaponAttack }] } }
  let valid (face : CardFace) :=
    [Talent.lightning, .ice, .elemental].any fun tag => face.supertypes.contains (.talent tag)
  let filter : CardFilter := { nameIn := ([eligible, skipped, blade].filter (valid ∘ CardDef.front)).map (·.front.name) }
  let pulse : CardDef :=
    { id := ⟨"simulation-pulse-of-several-attack-types"⟩
      front := { name := "Test next-attack Pulse", types := [.instant], keywords := [.legendary],
                 supertypes := [.talent .lightning, .talent .ice],
                 playEffect := some { body := .grant (.nextAttack filter) (.addPower (.const 4)) .thisTurn } } }
  let (armed, sword) ← placeCard (board [pulse, eligible, skipped, blade]) payer .weapon blade
  let (holding, source) ← placeInHand armed payer pulse
  let (withSkip, first) ← placeInHand holding payer skipped
  let (withMatch, second) ← placeInHand withSkip payer eligible
  let (ready, third) ← placeInHand withMatch payer eligible
  let play (id : ObjId) : Action := ⟨.player payer, .playCard id⟩
  let granted ← runActions ready (play source :: passBoth)
  let observe (state : GameState) (action : Action) : Option (GameState × Nat) := do
    let defending ← runActions state (action :: (passBoth ++ passBoth))
    let link ← defending.combat.bind CombatChain.activeLink?
    let after ← runActions defending (⟨.player opponent, .defendDone⟩ :: (passBoth ++ passBoth ++ passBoth ++ passBoth))
    return (after, linkAttackPower defending link)
  let (unspent, powerA) ← observe granted (play first)
  let window := if firstTurn then unspent else { unspent.finishTurnEffects with turn := unspent.turn + 1 }
  let selected := if weapon then (⟨.player payer, .attackWeapon sword⟩ : Action) else play second
  let (used, powerB) ← observe window selected
  let (done, powerC) ← observe used (play third)
  return granted.activeEffects.length == 1 && (granted.poolOf payer).actionPoints == 3 &&
    powerA == 2 && unspent.activeEffects.length == 1 && powerB == (if firstTurn then 6 else 2) &&
    used.activeEffects.isEmpty && powerC == 2 && done.lifeOf opponent == (if firstTurn then 20 else 24)

#guard [.lightning, .ice, .elemental].all fun talent => [true, false].all fun weapon =>
  [true, false].all fun firstTurn => volthaven talent weapon firstTurn == some true

-- ELE113 chooses up to two eligible action cards before payment,
-- then orders surviving targets on top and banishes the source action.
private def candlehold (count : Nat) (swap removed : Bool) : Option Bool := do
  let pulse : CardDef :=
    { id := ⟨"simulation-pulse-of-two-graveyard-targets"⟩
      front := { name := "Test two-card graveyard Pulse", types := [.action], defense := some 3,
                 keywords := [.legendary, .goAgain], supertypes := [.talent .earth, .talent .lightning],
                 cost := some { actionPoints := 1 }, playEffect := some { body := .prim (.banish .self_ false) } } }
  let card (name : String) (kind : CardType) (talent : Talent) : CardDef :=
    { id := ⟨name⟩, front := { name, types := [kind], supertypes := [.talent talent] } }
  let earth := card "Test Earth action choice" .action .earth
  let lightning := card "Test Lightning action choice" .action .lightning
  let elemental := card "Test Elemental action choice" .action .elemental
  let ice := card "Test wrong talent" .action .ice
  let instant := card "Test wrong card type" .instant .earth
  let (held, source) ← placeInHand (board [pulse, earth, lightning, elemental, ice, instant]) payer pulse
  let (withEarth, a) ← placeCard held payer .graveyard earth
  let (withLightning, b) ← placeCard withEarth payer .graveyard lightning
  let (withOther, c) ← placeCard withLightning payer .graveyard elemental
  let (withWrong, badTalent) ← placeCard withOther payer .graveyard ice
  let (withInstant, badType) ← placeCard withWrong payer .graveyard instant
  let (ready, top) ← placeCard withInstant payer .deck instant
  let (announced, events) ← applyFrame ready ⟨.player payer, .playCard source⟩
  let layer ← (announced.zone .stack).head?
  let zone := Zone.player payer .graveyard
  let eligible (state : GameState) (id : ObjId) :=
    state.locate id == some zone && (state.objectFace? id).any fun face =>
      face.hasType .action && [Talent.earth, .lightning, .elemental].any (fun talent => face.supertypes.contains (.talent talent))
  let choice : DeckSearchChoice :=
    { destination := zone, reveal := false, mayFail := true, shuffleAfter := false, searchesDeck := false }
  let staged := { announced with pending := [.chooseShuffleCards payer 2 ((ready.zone zone).filter (eligible ready)) [] false (some choice)] }
  let pick (id : Option ObjId) : Action := ⟨.player payer, .pickShuffleCard id⟩
  let want := [a, b].take count
  let selecting ← runActions staged (want.map (fun id => pick (some id)))
  let .chooseShuffleCards _ _ _ picked _ _ :: _ := selecting.pending | none
  let confirmed ← runActions selecting [pick none]
  let (paid, _) ← (advance 64 { confirmed with pending := announced.pending } events).toOption
  let disrupted ← if removed && picked.length == 2 then
    (moveObj paid a (.player payer .banished) .top false).map Prod.fst else some paid
  let waiting ← runActions disrupted [⟨.player payer, .pass⟩]
  let (resolving, _) ← applyFrame waiting ⟨.player opponent, .pass⟩
  let stillThere := picked.reverse.filter (eligible resolving)
  let place (id : ObjId) := Effect.prim (.moveCard (.declared id) .deck .top true)
  let chosenBody := match stillThere with
    | [first, second] => Effect.chooseOne (.ofList [.seqL [place second, place first], .seqL [place first, place second]])
    | [only] => place only
    | _ => .nop
  let work := Frame.run payer layer false [] [chosenBody]
  let (ordering, _) ← (advance 64 { resolving with pending := work :: resolving.pending } []).toOption
  let finished ← if stillThere.length == 2 then
    runActions ordering [⟨.player payer, .pickMode (if swap then 1 else 0)⟩] else some ordering
  let order := if swap then stillThere.reverse else stillThere
  let expected := order.filterMap ready.cardDefOf? |>.map (·.id)
  let positions := (finished.zone (.player payer .deck)).filterMap finished.cardDefOf? |>.map (·.id)
  return [a, b, c].all (fun id => (legalActions staged).contains (pick (some id))) &&
    [badTalent, badType].all (fun id => !(legalActions staged).contains (pick (some id))) &&
    (picked.reverse == want) && (paid.poolOf payer).actionPoints == 2 &&
    (finished.poolOf payer).actionPoints == 3 && (finished.zone (.player payer .deck)).getLast? == some top &&
    positions == expected ++ [instant.id] &&
    (finished.zone (.player payer .banished)).any (fun id => (finished.cardDefOf? id).any (·.id == pulse.id))

#guard [0, 1, 2].all fun count => [true, false].all fun swap => [true, false].all fun removed =>
  candlehold count swap removed == some true

-- ELE114 must pay its reaction cost. The bonus applies to matching
-- action cards already defending and excludes the reaction itself.
private def isenloft (talent : Talent) : Option Bool := do
  let pulse : CardDef :=
    { id := ⟨"simulation-pulse-of-defending-talent-cards"⟩
      front := { name := "Test paid defense reaction Pulse", types := [.defenseReaction], defense := some 6,
                 keywords := [.legendary], supertypes := [.talent .earth, .talent .ice],
                 cost := some { resources := 2 } } }
  let opposing := attack "Test attack against a reaction" .lightning
  let arrow := { opposing with front := { opposing.front with power := some 15 } }
  let qualifying := attack "Test defending card with candidate talent" talent
  let excluded := attack "Test defending card with excluded talent" .lightning
  let initial := ((board [pulse, arrow, qualifying, excluded]).setPool payer { resources := 2 }).setPool
    opponent { actionPoints := 1 }
  let rival := passBoth.reverse
  let active := { initial with active := some opponent, pending := [.priority opponent 0] }
  let (holding, source) ← placeInHand active opponent arrow
  let (withPulse, id) ← placeInHand holding payer pulse
  let (withMatching, first) ← placeInHand withPulse payer qualifying
  let (ready, second) ← placeInHand withMatching payer excluded
  let defending ← runActions ready (⟨.player opponent, .playCard source⟩ :: (rival ++ rival))
  let play : Action := ⟨.player payer, .playCard id⟩
  let valid := [Talent.earth, .ice, .elemental].contains talent
  let blocked ← runActions defending [⟨.player payer, .defendCard first⟩, ⟨.player payer, .defendCard second⟩]
  let reaction ← runActions blocked (⟨.player payer, .defendDone⟩ :: rival ++ [⟨.player opponent, .pass⟩])
  let paid ← runActions reaction [play]
  let resolved ← runActions paid passBoth
  let link ← resolved.combat.bind CombatChain.activeLink?
  let matching := link.defending.filter fun id =>
    (resolved.objectFace? id).any fun face =>
      face.hasType .action && [Talent.earth, .ice, .elemental].any (fun t => face.supertypes.contains (.talent t))
  let effects := matching.zipIdx.map fun (id, index) =>
    let time := resolved.nextTimestamp + index
    { id := time, source := id, controller := payer, target := EffectTarget.obj id,
      op := EffectOp.addDefense 1, duration := Duration.thisTurn, timestamp := ⟨time⟩ : ContinuousEffect }
  let strengthened := { resolved with activeEffects := effects, nextTimestamp := resolved.nextTimestamp + effects.length }
  let damage ← runActions strengthened rival
  return !(legalActions defending).contains play &&
    !(legalActions defending).contains ⟨.player payer, .defendCard id⟩ &&
    (legalActions reaction).contains play && (paid.poolOf payer).resources == 0 &&
    linkTotalDefense resolved link == 10 && effects.length == (if valid then 1 else 0) &&
    linkTotalDefense strengthened link == (if valid then 11 else 10) &&
    linkTotalDefense strengthened.finishTurnEffects link == 10 &&
    damage.lifeOf payer == (if valid then 26 else 25)

#guard [.earth, .ice, .elemental, .lightning].all fun talent => isenloft talent == some true

end FabTest.ElePulseSimulations

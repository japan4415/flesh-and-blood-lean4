module

import FabTest.CruSimulationFixtures
import FabCards.ThroughEle
meta import FabTest.CruSimulationFixtures
meta import FabCards.ThroughEle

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
  let pulse ← FabCards.throughEleDB.find? ⟨"ELE_112_R"⟩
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
private def candlehold (count removed : Nat) (swap : Bool) : Option Bool := do
  let pulse ← FabCards.throughEleDB.find? ⟨"ELE_113_Y"⟩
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
  let (withHidden, hiddenTarget) ← placeCard withInstant payer .graveyard earth
  let hidden := updateSingleObject withHidden hiddenTarget (fun object => { object with faceDown := true })
  let (ready, top) ← placeCard hidden payer .deck instant
  let zone := Zone.player payer .graveyard
  let staged ← runActions ready [⟨.player payer, .playCard source⟩]
  let layer ← (staged.zone .stack).head?
  let pick (id : Option ObjId) : Action := ⟨.player payer, .pickShuffleCard id⟩
  let want := [a, b].take count
  let selecting ← runActions staged (want.map (fun id => pick (some id)))
  let .chooseShuffleCards _ _ _ picked _ _ :: _ := selecting.pending | none
  let (paid, declarations) ← (step 64 selecting (pick none)).toOption
  let disrupted ← (want.take removed).foldlM (fun state id =>
    (moveRuleObj state id (.player payer .banished)).map Prod.fst) paid
  let ordering ← runActions disrupted passBoth
  let stillThere := want.drop removed
  let order := if swap then stillThere.reverse else stillThere
  let finished ← if order.length == 2 then
    runActions ordering ((order.map (fun id => pick (some id))) ++ [pick none]) else some ordering
  let targets := declarations.filterMap fun
    | .targetedGraveyardCard source target => if source == layer then some target else none
    | _ => none
  let expected := order.filterMap ready.cardDefOf? |>.map (·.id)
  let positions := (finished.zone (.player payer .deck)).filterMap finished.cardDefOf? |>.map (·.id)
  return [a, b, c].all (fun id => (legalActions staged).contains (pick (some id))) &&
    [badTalent, badType, hiddenTarget].all (fun id => !(legalActions staged).contains (pick (some id))) &&
    targets == want &&
    (staged.poolOf payer).actionPoints == 3 && (paid.zone zone) == (ready.zone zone) &&
    (picked.reverse == want) && (paid.poolOf payer).actionPoints == 2 &&
    (finished.poolOf payer).actionPoints == 3 && (finished.zone (.player payer .deck)).getLast? == some top &&
    positions == expected ++ [instant.id] &&
    (finished.zone (.player payer .banished)).any (fun id => (finished.cardDefOf? id).any (·.id == pulse.id))

#guard [0, 1, 2].all fun count => [0, 1, 2].all fun removed => [true, false].all fun swap =>
  candlehold count removed swap == some true

-- ELE114 applies once to each matching action card while it defends.
private def isenloft (talent : Talent) : Option Bool := do
  let pulse ← FabCards.throughEleDB.find? ⟨"ELE_114_B"⟩
  let opposing := attack "Test attack against a reaction" .lightning
  let arrow := { opposing with front := { opposing.front with power := some 15 } }
  let candidate := attack "Test defending card with candidate talent" talent
  let qualifying := if talent == .earth then
      { candidate with front := { candidate.front with supertypes := [.talent .earth, .talent .ice] } }
    else candidate
  let excluded := attack "Test defending card with excluded talent" .lightning
  let initial := ((board [pulse, arrow, qualifying, excluded]).setPool payer { resources := 2 }).setPool
    opponent { actionPoints := 2 }
  let rival := passBoth.reverse
  let active := { initial with active := some opponent, pending := [.priority opponent 0] }
  let (holding, source) ← placeInHand active opponent arrow
  let (withFollowUp, followUp) ← placeInHand holding opponent arrow
  let (withPulse, id) ← placeInHand withFollowUp payer pulse
  let (withMatching, first) ← placeInHand withPulse payer qualifying
  let (withExcluded, second) ← placeInHand withMatching payer excluded
  let (ready, held) ← placeInHand withExcluded payer qualifying
  let defending ← runActions ready (⟨.player opponent, .playCard source⟩ :: (rival ++ rival))
  let play : Action := ⟨.player payer, .playCard id⟩
  let valid := [Talent.earth, .ice, .elemental].contains talent
  let blocked ← runActions defending [⟨.player payer, .defendCard first⟩, ⟨.player payer, .defendCard second⟩]
  let reaction ← runActions blocked (⟨.player payer, .defendDone⟩ :: rival ++ [⟨.player opponent, .pass⟩])
  let paid ← runActions reaction [play]
  let resolved ← runActions paid passBoth
  let link ← resolved.combat.bind CombatChain.activeLink?
  let damage ← runActions resolved rival
  let closed ← runActions damage (rival ++ rival)
  let nextDefense ← runActions closed (⟨.player opponent, .playCard followUp⟩ :: (rival ++ rival))
  let later ← runActions nextDefense [⟨.player payer, .defendCard held⟩]
  let laterLink ← later.combat.bind CombatChain.activeLink?
  return !(legalActions defending).contains play &&
    !(legalActions defending).contains ⟨.player payer, .defendCard id⟩ &&
    (legalActions reaction).contains play && (paid.poolOf payer).resources == 0 &&
    linkTotalDefense resolved link == (if valid then 11 else 10) &&
    (resolved.characteristics held).any (·.defense == some 2) &&
    linkTotalDefense resolved.finishTurnEffects link == 10 &&
    linkTotalDefense later laterLink == (if valid then 3 else 2) &&
    damage.lifeOf payer == (if valid then 26 else 25)

#guard [.earth, .ice, .elemental, .lightning].all fun talent => isenloft talent == some true

end FabTest.ElePulseSimulations

module

import FabTest.CruSimulationFixtures
meta import FabTest.CruSimulationFixtures

/-! # Tales of Aria Earth defense and graveyard targeting -/

namespace FabTest.EleEarthTargetSimulations

open Fab FabTest.CruSimulationFixtures

private def board (cards : List CardDef) : GameState :=
  let initial : GameState :=
    { config := GameConfig.ccDuel, cards := ⟨cards⟩, turn := 3, active := some payer
      turnOrder := [payer, opponent], phase := .actionPhase, pending := [.priority payer 0] }
  ((initial.setLife payer 30).setLife opponent 30).setPool payer { resources := 2, actionPoints := 1 }

-- ELE125–ELE127 select an Earth or Elemental action that is defending
-- now. A matching card still in hand and a defending Ice card are ineligible.
private def shelter (amount : Nat) (elemental : Bool) : Option Bool := do
  let instant : CardDef :=
    { id := ⟨"simulation-conditional-earth-defense-instant"⟩
      front := { name := "Test Earth defending modifier", types := [.instant], cost := some {} } }
  let attack : CardDef :=
    { id := ⟨"simulation-attack-into-earth-defense"⟩
      front := { name := "Test attack into an Earth defense", types := [.action], subtypes := [.attack],
                 power := some 10, cost := some { actionPoints := 1 } } }
  let card (name : String) (talent : Talent) : CardDef :=
    { id := ⟨name⟩, front := { name, types := [.action], defense := some 2, supertypes := [.talent talent] } }
  let valid := card "Test chosen defending action" (if elemental then .elemental else .earth)
  let wrong := card "Test defending Ice action" .ice
  let initial := (board [instant, attack, valid, wrong]).setPool opponent { actionPoints := 1 }
  let opposing := { initial with active := some opponent, pending := [.priority opponent 0] }
  let (armed, source) ← placeInHand opposing opponent attack
  let (withInstant, id) ← placeInHand armed payer instant
  let (withValid, first) ← placeInHand withInstant payer valid
  let (withWrong, second) ← placeInHand withValid payer wrong
  let (ready, spare) ← placeInHand withWrong payer valid
  let rival := passBoth.reverse
  let defending ← runActions ready (⟨.player opponent, .playCard source⟩ :: (rival ++ rival))
  let blocked ← runActions defending [⟨.player payer, .defendCard first⟩, ⟨.player payer, .defendCard second⟩]
  let reaction ← runActions blocked (⟨.player payer, .defendDone⟩ :: rival ++ [⟨.player opponent, .pass⟩])
  let link ← reaction.combat.bind CombatChain.activeLink?
  let matching (state : GameState) (obj : ObjId) :=
    link.defending.contains obj && (state.objectFace? obj).any (fun face =>
      face.hasType .action && [Talent.earth, .elemental].any (fun tag => face.supertypes.contains (.talent tag)))
  let [target] ← some (link.defending.filter (matching reaction)) | none
  let paid ← runActions reaction [⟨.player payer, .playCard id⟩]
  let layer ← (paid.zone .stack).head?
  let responding ← runActions paid [⟨.player payer, .pass⟩]
  let (waiting, events) ← applyFrame responding ⟨.player opponent, .pass⟩
  let timed : ContinuousEffect :=
    { id := waiting.nextTimestamp, source := layer, controller := payer, target := .obj target,
      op := .addDefense amount, duration := .thisChainLink, timestamp := ⟨waiting.nextTimestamp⟩ }
  let altered := if matching waiting target then
    { waiting with activeEffects := waiting.activeEffects ++ [timed], nextTimestamp := waiting.nextTimestamp + 1 }
    else waiting
  let (resolved, _) ← (advance 64 altered events).toOption
  let damaged ← runActions resolved rival
  return !(matching reaction spare) && link.defending.length == 2 && linkTotalDefense reaction link == 4 &&
    linkTotalDefense resolved link == 4 + amount && damaged.lifeOf payer == 24 + Int.ofNat amount &&
    (paid.poolOf payer).resources == 2 && (paid.poolOf payer).actionPoints == 1

#guard [4, 3, 2].all fun amount => [true, false].all fun elemental => shelter amount elemental == some true

-- ELE140–ELE142 check the printed cost floor and the game's play origin.
-- The chosen card moves to the bottom before any arsenal draw.
private def sow (floor : Nat) (arsenal short : Bool) : Option Bool := do
  let draw := Effect.ifThen .playedFromArsenal (.prim (.draw .controller (.const 1))) .nop
  let spell : CardDef :=
    { id := ⟨"simulation-earth-cost-filtered-retrieval"⟩
      front := { name := "Test filtered Earth graveyard action", types := [.action], keywords := [.goAgain],
                 supertypes := [.talent .earth], defense := some 2,
                 cost := some { resources := 1, actionPoints := 1 },
                 playEffect := some { body := .seqL [.prim (.banish .self_ false), draw] } } }
  let action (name : String) (tag : Talent) (cost : Nat) : CardDef :=
    { id := ⟨name⟩
      front := { name, types := [.action], supertypes := [.talent tag], cost := some { resources := cost } } }
  let atLimit := action "Test Elemental card at the cost threshold" .elemental floor
  let small := action "Test Earth card below the threshold where possible" .earth (floor - 1)
  let wrong := action "Test Ice card above the threshold" .ice (floor + 1)
  let physical := if arsenal then ZoneKind.arsenal else .hand
  let (holding, source) ← placeCard (board [spell, atLimit, small, wrong]) payer physical spell
  let (withCandidate, target) ← placeCard holding payer .graveyard atLimit
  let (withCheap, cheaper) ← placeCard withCandidate payer .graveyard small
  let (ready, other) ← placeCard withCheap payer .graveyard wrong
  let withDeck ← if short then some ready else (placeCard ready payer .deck wrong).map Prod.fst
  let (announced, events) ← applyFrame withDeck ⟨.player payer, .playCard source⟩
  let layer ← (announced.zone .stack).head?
  let zone := Zone.player payer .graveyard
  let matchCard (state : GameState) (id : ObjId) :=
    state.locate id == some zone && (state.objectFace? id).any fun face =>
      face.hasType .action && [Talent.earth, .elemental].any (fun tag => face.supertypes.contains (.talent tag)) &&
      face.cost.any (fun cost => cost.resources >= floor)
  let selection : DeckSearchChoice :=
    { destination := zone, reveal := false, mayFail := false, shuffleAfter := false, searchesDeck := false }
  let options := (withDeck.zone zone).filter (matchCard withDeck)
  let choosing := { announced with pending := [.chooseShuffleCards payer 1 options [] false (some selection)] }
  let pick (choose : Option ObjId) : Action := ⟨.player payer, .pickShuffleCard choose⟩
  let locked ← runActions choosing [pick (some target), pick none]
  let (paid, _) ← (advance 64 { locked with pending := announced.pending } events).toOption
  let firstPass ← runActions paid [⟨.player payer, .pass⟩]
  let (resolving, _) ← applyFrame firstPass ⟨.player opponent, .pass⟩
  let moved := Frame.run payer layer arsenal [] [.prim (.moveCard (.declared target) .deck .bottom true)]
  let (finished, _) ← (advance 64 { resolving with pending := moved :: resolving.pending } []).toOption
  let names (state : GameState) (zone : ZoneKind) :=
    (state.zone (.player payer zone)).filterMap state.cardDefOf? |>.map (·.id)
  return (legalActions choosing).contains (pick (some target)) &&
    (legalActions choosing).contains (pick (some cheaper)) == (floor == 0) &&
    !(legalActions choosing).contains (pick (some other)) &&
    !(legalActions choosing).contains (pick none) && (paid.poolOf payer).resources == 1 &&
    (finished.poolOf payer).actionPoints == 1 && names finished .banished == [spell.id] &&
    names finished .hand == (if arsenal then [if short then atLimit.id else wrong.id] else []) &&
    names finished .deck ==
      (if !short && !arsenal then [wrong.id] else []) ++ (if short && arsenal then [] else [atLimit.id])

#guard [0, 1, 2].all fun floor => [true, false].all fun arsenal => [true, false].all fun short =>
  sow floor arsenal short == some true

end FabTest.EleEarthTargetSimulations

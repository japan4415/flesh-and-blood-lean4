module

import FabTest.CruSimulationFixtures
import FabCards.ThroughEle
meta import FabTest.CruSimulationFixtures
meta import FabCards.ThroughEle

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
private def sow (cardId : String) (floor : Nat) (arsenal short removed : Bool) : Option Bool := do
  let spell ← FabCards.throughEleDB.find? ⟨cardId⟩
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
  let play : Action := ⟨.player payer, .playCard source⟩
  let announced ← runActions withDeck [play]
  let layer ← (announced.zone .stack).head?
  let pick (id : ObjId) : Action := ⟨.player payer, .pickObjectTarget id⟩
  let (paid, events) ← (step 64 announced (pick target)).toOption
  let response ← if removed then (moveRuleObj paid target (.player payer .banished)).map Prod.fst else some paid
  let finished ← runActions response passBoth
  let names (state : GameState) (zone : ZoneKind) :=
    (state.zone (.player payer zone)).filterMap state.cardDefOf? |>.map (·.id)
  let actions := legalActions announced
  return !(legalActions holding).contains play && actions.contains (pick target) &&
    actions.contains (pick cheaper) == (floor == 0) && !actions.contains (pick other) &&
    events.contains (.targetedGraveyardCard layer target) && (paid.poolOf payer).resources == 1 &&
    (finished.poolOf payer).actionPoints == 1 &&
    names finished .banished == [spell.id] ++ (if removed then [atLimit.id] else []) &&
    names finished .hand == (if !arsenal then [] else if !short then [wrong.id]
      else if removed then [] else [atLimit.id]) &&
    names finished .deck ==
      (if !short && !arsenal then [wrong.id] else []) ++
      (if removed || (short && arsenal) then [] else [atLimit.id])

#guard [("ELE_140_R", 0), ("ELE_141_Y", 1), ("ELE_142_B", 2)].all fun (id, floor) =>
  [true, false].all fun arsenal => [true, false].all fun short => [true, false].all fun removed =>
    sow id floor arsenal short removed == some true

end FabTest.EleEarthTargetSimulations

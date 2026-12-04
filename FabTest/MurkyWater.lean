module

import FabCards.MST
import FabTest.CruSimulationFixtures
meta import FabCards.MST
meta import FabTest.CruSimulationFixtures

namespace FabTest.MurkyWater

open Fab FabCards FabTest.CruSimulationFixtures

private def arrow := MST.MST_233_R

private def bow : CardDef := {
  id := ⟨"Murky Bow"⟩,
  front := { name := "Murky Bow", types := [.weapon], subtypes := [.bow] } }

private def trap (name : String) (cost : Option AssetCost := some {}) : CardDef := {
  id := ⟨name⟩, front := { name, types := [.defenseReaction], subtypes := [.trap], cost } }

private def first := trap "Murky First"
private def second := trap "Murky Second"
private def third := trap "Murky Third"
private def equipment := trap "Murky Costless Equipment" none
private def unrelated := trap "Murky Unrelated"

private def board : GameState :=
  let s : GameState := {
    config := .ccDuel, cards := ⟨[arrow, bow, first, second, third, equipment, unrelated]⟩
    active := some payer, turn := 3, phase := .actionPhase, turnOrder := [payer, opponent]
    pending := [.priority payer 0] }
  ((s.setLife payer 30).setLife opponent 30).setPool payer { actionPoints := 1, resources := 2 }

private def act (kind : ActionKind) : Action := ⟨.player payer, kind⟩
private def pick (id : Option ObjId) : Action := act (.pickShuffleCard id)

private def hit (aimed full : Bool) : Option Bool := do
  let (s, _) ← placeCard board payer .weapon bow
  let (s, card) ← placeCard s payer .arsenal arrow
  let s := if aimed then updateSingleObject s card (·.addCounterVal .aim 1) else s
  let (s, refused) ← placeCard s payer .graveyard equipment
  let (s, firstId) ← placeCard s payer .graveyard first
  let (s, secondId) ← placeCard s payer .graveyard second
  let (s, thirdId) ← placeCard s payer .graveyard third
  let (s, unrelatedId) ← placeCard s payer .banished unrelated
  let attacking ← runActions s (act (.playCard card) :: passBoth ++ passBoth)
  let link ← attacking.combat.bind CombatChain.activeLink?
  let attacking ← if full then (placeCard attacking payer .arsenal unrelated).map Prod.fst else some attacking
  let reached ← runActions attacking (⟨.player opponent, .defendDone⟩ :: passBoth ++ passBoth)
  let choosing ← resolveSingleTrigger reached
  let .chooseShuffleCards owner 3 candidates [] false _ :: _ := choosing.pending | none
  let declined ← runActions choosing [pick none]
  let onePicked ← runActions choosing [pick (some firstId)]
  let filled ← runActions onePicked [pick (some secondId), pick (some thirdId)]
  let (banished, events) ← (step 64 filled (pick none)).toOption
  let zone : Zone := .player payer .banished
  let .chanceShufflePrefix chosenZone 3 :: _ := banished.pending | none
  let recent := (banished.zone zone).take 3
  let selected ← recent.find? fun id => (banished.cardDefOf? id).any (·.id == second.id)
  let final ← runActions banished [⟨.chance, .shuffleOrder (selected :: recent.erase selected)⟩]
  let loaded := (final.zone (.player payer .arsenal)).head?
  return arrow.wfBool && linkAttackPower attacking link == (if aimed then 7 else 6) &&
    linkHasKeyword attacking link .dominate == aimed && owner == payer &&
    candidates.length == 3 && !(candidates.contains refused) && chosenZone == zone &&
    !(legalActions onePicked).contains (pick none) && (declined.zone zone) == [unrelatedId] &&
    (events.countP fun | .banished _ _ true _ => true | _ => false) == 3 &&
    (final.zone zone).contains unrelatedId && (final.zone zone).length == (if full then 4 else 3) &&
    (loaded.bind final.cardDefOf?).any (fun c => c.id == (if full then unrelated.id else second.id)) &&
    (full || (loaded.bind final.obj?).any (·.faceDown))

#guard hit true false == some true
#guard hit false true == some true

end FabTest.MurkyWater

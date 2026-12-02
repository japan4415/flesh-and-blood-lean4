module

import FabCards.DYN
import FabTest.CruSimulationFixtures
meta import FabCards.DYN
meta import FabTest.CruSimulationFixtures

namespace FabTest.HyperDriverSupport

open Fab FabCards FabTest.CruSimulationFixtures

private def driver (color : ColorStrip) : CardDef :=
  match color with
  | .red => ARC.ARC_036_R
  | .yellow => DYN.DYN_111_Y
  | .blue => DYN.DYN_112_B

private def deliveredCards := [DYN.DYN_107_R, DYN.DYN_108_Y, DYN.DYN_109_B]
private def blessings := [DYN.DYN_098_R, DYN.DYN_099_Y, DYN.DYN_100_B]
private def colors : List ColorStrip := [.red, .yellow, .blue]

private def item (cost : Nat) (mechanologist : Bool := true) : CardDef :=
  { id := ⟨"fixture-hyper-driver-item-" ++ reprStr (cost, mechanologist)⟩
    front := {
      name := "Fixture item", types := [.action], subtypes := [.item]
      supertypes := if mechanologist then [.class_ .mechanologist] else []
      cost := some { actionPoints := 1, resources := cost } } }

private def boostAttack : CardDef :=
  { id := ⟨"fixture-hyper-driver-boost"⟩
    front := {
      name := "Fixture Boost", supertypes := [.class_ .mechanologist], types := [.action], subtypes := [.attack]
      cost := some { actionPoints := 1 }, power := some 1, keywords := [.boost] } }

private def board : GameState :=
  let s : GameState := {
    config := .ccDuel, cards := ⟨colors.map driver ++ deliveredCards ++ blessings ++
      [boostAttack, item 0, item 1, item 2, item 0 false]⟩
    active := some payer, turn := 7, phase := .actionPhase, turnOrder := [payer, opponent]
    pending := [.priority payer 0] }
  ((s.setLife payer 40).setLife opponent 40).setPool payer { resources := 12, actionPoints := 8 }

private def act (kind : ActionKind) : Action := ⟨.player payer, kind⟩
private def other (kind : ActionKind) : Action := ⟨.player opponent, kind⟩
private def pick (id : Option ObjId) : Action := act (.pickShuffleCard id)

private def countInArena (s : GameState) (card : CardDef) : Nat :=
  (s.zone (.player payer .permanent)).countP fun id => (s.cardDefOf? id).any (·.id == card.id)

private def recover (aura : CardDef) (limit : Nat) (decline : Bool) : Option Bool := do
  let (s, source) ← placeCard board payer .permanent aura
  let (s, red) ← placeCard s payer .graveyard (driver .red)
  let (s, blue) ← placeCard s payer .banished (driver .blue)
  let (s, yellow) ← placeCard s payer .graveyard (driver .yellow)
  let (s, hidden) ← placeCard s payer .banished (driver .red)
  let (s, otherItem) ← placeCard s payer .graveyard (item 0)
  let hiddenBoard := updateSingleObject s hidden (fun obj => { obj with faceDown := true })
  let opening := { hiddenBoard with
    phase := .startPhase, pending := [.startPhaseWork payer, .actionPhaseStart payer] }
  let (queued, _) ← (advance 64 opening []).toOption
  let [trigger] := queued.pendingTriggers | none
  let choosing ← runActions queued [act (.pickTriggerStart payer), act (.pickTrigger trigger.id)]
  let chosen := if decline then [] else ([red, blue, yellow].take limit)
  let done ← runActions choosing (chosen.map (pick ∘ some) ++ [pick none])
  let observed := (legalActions choosing).filterMap fun action =>
    match action.kind with
    | .pickShuffleCard (some id) => some id
    | _ => none
  return aura.front.wfBool && choosing.locate source == none &&
    [red, blue, yellow].all observed.contains && !observed.contains hidden && !observed.contains otherItem &&
    (done.zone (.player payer .permanent)).length == chosen.length &&
    [(.red, 3), (.blue, 1), (.yellow, 2)].all (fun (color, steam) =>
      (done.zone (.player payer .permanent)).all (fun id => (done.cardDefOf? id).any (·.id == (driver color).id) |>
        fun same => !same || (done.obj? id).any (fun obj => obj.counterCount .steam == steam)))

#guard (blessings.zip [3, 2, 1]).all fun (aura, limit) =>
  [false, true].all fun decline => recover aura limit decline == some true

private def delivery (card : CardDef) (boosts : Nat) : Option Bool := do
  let (s, free) ← placeInHand board payer (item 0)
  let (s, one) ← placeInHand s payer (item 1)
  let (s, two) ← placeInHand s payer (item 2)
  let (s, wrongClass) ← placeInHand s payer (item 0 false)
  let (s, id) ← placeInHand s payer card
  let s := { s with boostsOnChain := List.replicate boosts payer, boostsThisTurn := [payer, payer, payer] }
  let opened ← runActions s (act (.playCard id) :: passBoth ++ passBoth)
  let hit ← runActions opened (other .defendDone :: passBoth ++ passBoth)
  let selecting ← resolveSingleTrigger hit
  let done ← runActions selecting [pick (some ([free, one, two][boosts]?.getD free)), pick none]
  let observed := legalActions selecting
  return card.front.wfBool && observed.contains (pick (some free)) &&
    observed.contains (pick (some one)) == (boosts >= 1) &&
    observed.contains (pick (some two)) == (boosts >= 2) &&
    !observed.contains (pick (some wrongClass)) &&
    countInArena done (item boosts) == 1

#guard deliveredCards.all fun card => [0, 1, 2].all fun boosts => delivery card boosts == some true

private def consumption (color : ColorStrip) (starting : Nat) : Option Bool := do
  let driver := driver color
  let (s, id) ← placeInHand board payer driver
  let settled ← runActions s (act (.playCard id) :: passBoth)
  let [source] := settled.zone (.player payer .permanent) | none
  let s ← ([0, 1] : List Nat).foldlM (fun state _ => do
    let (s, _) ← placeCard state payer .deck (item 0)
    some s) settled
  let payBoost (s : GameState) : Option GameState := do
    let (s, missile) ← placeInHand s payer boostAttack
    runActions s [act (.playCard missile), act (.pickMay true)]
  let paid ← payBoost s
  let triggered ← resolveSingleTrigger paid
  let destroyed ← if starting == 1 then resolveSingleTrigger triggered else some triggered
  let defending ← runActions destroyed (passBoth ++ passBoth)
  let between ← runActions defending (other .defendDone :: passBoth ++ passBoth ++ passBoth)
  let second ← payBoost between
  return paid.pendingTriggers.length == 1 && second.pendingTriggers.isEmpty &&
    (destroyed.poolOf payer).resources == (settled.poolOf payer).resources + 1 &&
    (if starting == 1 then (destroyed.locate source).isNone
      else (destroyed.obj? source).any (fun obj => obj.counterCount .steam == starting - 1))

#guard [(ColorStrip.yellow, 2), (.blue, 1)].all fun (color, steam) => consumption color steam == some true

end FabTest.HyperDriverSupport

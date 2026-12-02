module

import FabCards.DYN
import FabTest.CruSimulationFixtures
meta import FabCards.DYN
meta import FabTest.CruSimulationFixtures

namespace FabTest.MechanologistEntryAndHits

open Fab FabTest.CruSimulationFixtures

private def mainline := FabCards.DYN.DYN_093_R
private def keg := FabCards.DYN.DYN_094_B

private def arm (subtype : Subtype) (classKind : ClassType) : CardDef :=
  { id := ⟨"fixture-mechanologist-arm-" ++ reprStr (subtype, classKind)⟩
    front := {
      name := "Fixture weapon", types := [.weapon], subtypes := [subtype, .oneHanded]
      supertypes := [.class_ classKind], power := some 3
      abilities := [FabCards.WTR.weaponAttackAbility 1] } }

private def blade := arm .sword .warrior
private def gun := arm .gun .mechanologist
private def pistol := arm .pistol .mechanologist

private def equipment : CardDef :=
  { id := ⟨"fixture-mechanologist-head"⟩
    front := { name := "Fixture head equipment", types := [.equipment], subtypes := [.head], defense := some 1 } }

private def item (cost : Nat) : CardDef :=
  { id := ⟨"fixture-mainline-item-" ++ toString cost⟩
    front := {
      name := "Fixture item", types := [.action], subtypes := [.item], supertypes := [.class_ .mechanologist]
      cost := some { resources := cost, actionPoints := 1 } } }

private def deploy : CardDef :=
  { id := ⟨"fixture-mainline-deploy"⟩
    front := {
      name := "Fixture deployment", types := [.action], cost := some { actionPoints := 1 }
      playEffect := some { body := .prim (.putHandPermanent .controller { nameIn := ["Fixture item"] }) } } }

private def board : GameState :=
  let s : GameState := {
    config := .ccDuel, cards := ⟨[mainline, keg, blade, gun, pistol, equipment, item 1, item 3, deploy]⟩
    turn := 4, active := some payer, phase := .actionPhase, turnOrder := [payer, opponent]
    pending := [.priority payer 0] }
  ((s.setLife payer 40).setLife opponent 40).setPool payer { resources := 15, actionPoints := 8 }

private def act (kind : ActionKind) : Action := ⟨.player payer, kind⟩
private def other (kind : ActionKind) : Action := ⟨.player opponent, kind⟩

private def play (s : GameState) (card : CardDef) : Option GameState := do
  let (s, id) ← placeInHand s payer card
  runActions s (act (.playCard id) :: passBoth)

private def playByEffect (s : GameState) (card : CardDef) : Option GameState := do
  let (s, id) ← placeInHand s payer card
  let choosing ← play s deploy
  runActions choosing [act (.pickShuffleCard (some id)), act (.pickShuffleCard none)]

private def counters (s : GameState) (id : ObjId) : Option Nat :=
  (s.obj? id).map (·.counterCount .steam)

private def transfer (byEffect accept : Bool) : Option Bool := do
  let entered ← play board mainline
  let [source] := entered.zone (.player payer .permanent) | none
  let idle ← resolveSingleTrigger entered
  let idle := updateSingleObject idle source (fun obj => (obj.clearCounterVal .steam).addCounterVal .steam 1)
  let expensive ← play idle (item 3)
  let eligible ← if byEffect then playByEffect expensive (item 1) else play expensive (item 1)
  let [receiver] := (eligible.zone (.player payer .permanent)).filter (fun id =>
      (eligible.cardDefOf? id).any (·.id == (item 1).id)) | none
  let offered ← resolveSingleTrigger eligible
  let moved ← runActions offered [act (.pickMode (if accept then 0 else 1))]
  let done ← if accept then resolveSingleTrigger moved else some moved
  return mainline.front.wfBool && counters entered source == some 5 &&
    expensive.pendingTriggers.isEmpty && eligible.pendingTriggers.length == 1 &&
    counters offered receiver == some 0 &&
    counters done receiver == some (if accept then 1 else 0) &&
    (done.locate source).isNone == accept &&
    moved.pendingTriggers.length == (if accept then 1 else 0)

#guard [false, true].all fun byEffect => [false, true].all fun accept => transfer byEffect accept == some true

private def fire (s : GameState) (source : ObjId) : Option GameState :=
  runActions s (act (.attackWeapon source) :: passBoth ++ passBoth)

private def barrel (sourceCard : CardDef) (covered accept : Bool) : Option Bool := do
  let (s, pot) ← placeCard board payer .permanent keg
  let (s, weapon) ← placeCard s payer .weapon sourceCard
  let (s, sword) ← placeCard s payer .weapon blade
  let (s, helmet) ← placeCard s opponent .head equipment
  let initial ← fire s sword
  let defending := if covered then [other (.defendCard helmet)] else []
  let between ← runActions initial (defending ++ [other .defendDone] ++ passBoth ++ passBoth ++ passBoth)
  let opened ← fire between weapon
  let hit ← runActions opened (other .defendDone :: passBoth ++ passBoth)
  let offered ← if sourceCard.id == gun.id then resolveSingleTrigger hit else some hit
  let shouldChoose := covered && sourceCard.id == gun.id
  let finished ← if shouldChoose then runActions offered [act (.pickMode (if accept then 0 else 1))]
    else some offered
  return keg.front.wfBool && (hit.pendingTriggers.length == (if sourceCard.id == gun.id then 1 else 0)) &&
    (legalActions offered).contains (act (.pickMode 0)) == shouldChoose &&
    (finished.locate pot).isNone == (shouldChoose && accept) &&
    (finished.zone (.player opponent .graveyard)).length == (if shouldChoose && accept then 1 else 0)

#guard [gun, pistol].all fun card => [true, false].all fun covered =>
  [true, false].all fun accept => barrel card covered accept == some true

end FabTest.MechanologistEntryAndHits

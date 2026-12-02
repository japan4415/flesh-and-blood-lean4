module

import FabCards.FST
import FabCards.ROS
import FabTest.CruSimulationFixtures
meta import FabCards.FST
meta import FabCards.ROS
meta import FabTest.CruSimulationFixtures

namespace FabTest.RosettaUtilitySimulations

open Fab FabCards FabTest.CruSimulationFixtures

private def actionCard (name : String) (subtypes : List Subtype := []) (resources : Nat := 0) : CardDef :=
  { id := ⟨name⟩, front := { name, types := [.action], subtypes, cost := some { actionPoints := 1, resources } } }

private def filler := actionCard "Fixture ordinary action"
private def aura := actionCard "Fixture ordinary aura" [.aura] 3
private def sigil := actionCard "Fixture Sigil aura" [.aura]
private def falseSigil := actionCard "Fixture Sigil action"
private def instantCard : CardDef :=
  { id := ⟨"fixture-ordinary-instant"⟩, front := { name := "Fixture instant", types := [.instant] } }
private def lightning : CardDef :=
  { id := ⟨"fixture-lightning-instant"⟩
    front := { name := "Fixture Lightning instant", types := [.instant], supertypes := [.talent .lightning] } }

private def board (cards : List CardDef) : GameState :=
  let s : GameState := {
    config := .ccDuel, cards := ⟨cards⟩, active := some payer, phase := .actionPhase, turn := 5
    turnOrder := [payer, opponent], pending := [.priority payer 0] }
  ((s.setLife payer 30).setLife opponent 30).setPool payer { actionPoints := 4, resources := 8 }

private def act (kind : ActionKind) : Action := ⟨.player payer, kind⟩

private def play (s : GameState) (id : ObjId) (asInstant : Bool := false) : Option GameState :=
  runActions s (act (.playCard id asInstant) :: passBoth)

private def aurora (hero : CardDef) : Option Bool := do
  let token := ELE.ELE_110
  let (s, source) ← placeCard (board [hero, instantCard, lightning, token]) payer .hero hero
  let (s, plain) ← placeInHand s payer instantCard
  let (s, electric) ← placeInHand s payer lightning
  let activation := act (.activateAbility source 0)
  let ordinary ← play s plain
  let ready ← play ordinary electric
  let rewarded ← runActions ready (activation :: passBoth)
  return !(legalActions s).contains activation && !(legalActions ordinary).contains activation &&
    (legalActions ready).contains activation && !(legalActions rewarded).contains activation &&
    (rewarded.poolOf payer).resources == 6 && (rewarded.poolOf payer).actionPoints == 4 &&
    controlledPermanentCount rewarded payer token.id == 1

#guard [ROS.ROS_007, FST.AUR_001].all fun hero => aurora hero == some true

private def oscilio (hero : CardDef) : Option Bool := do
  let (s, source) ← placeCard (board [hero, filler, instantCard, lightning]) payer .hero hero
  let (s, ordinary) ← placeInHand s payer filler
  let (s, _) ← placeInHand s payer lightning
  let (s, toPay) ← placeInHand s payer instantCard
  let (s, _) ← placeCard s payer .deck filler
  let activation := act (.activateAbility source 0)
  let selecting ← runActions s [activation]
  let pick (id : ObjId) := act (.pickShuffleCard (some id))
  let confirm := act (.pickShuffleCard none)
  let chosen ← runActions selecting [pick toPay]
  let (paid, events) ← (step 64 chosen confirm).toOption
  let done ← runActions paid passBoth
  return (legalActions selecting).contains (pick toPay) &&
    !(legalActions selecting).contains (pick ordinary) && !(legalActions selecting).contains confirm &&
    (chosen.zone (.player payer .hand)).contains toPay &&
    events.any (fun | .discarded who _ => who == payer | _ => false) &&
    (paid.zone (.player payer .hand)).length == 2 && (done.zone (.player payer .hand)).length == 3 &&
    (paid.zone (.player payer .graveyard)).any (fun id => (paid.cardDefOf? id).any (·.id == instantCard.id)) &&
    !(legalActions done).contains activation

#guard [ROS.ROS_019, ROS.ROS_020].all fun hero => oscilio hero == some true

private def dirge (card : CardDef) (count : Nat) : Option Bool := do
  let token := ARC.runechantToken
  let s := board [card, aura, token]
  let (s, rival) ← placeCard s opponent .permanent aura
  let (s, casting) ← placeInHand s payer card
  let noneOwned ← play s casting
  let withAura := createTokens s payer token.id 1
  let rewarded ← play withAura casting
  return controlledPermanentCount noneOwned payer token.id == 0 &&
    controlledPermanentCount rewarded payer token.id == count &&
    rewarded.locate rival == some (.player opponent .permanent) &&
    (noneOwned.poolOf payer).actionPoints == 4 && (rewarded.poolOf payer).actionPoints == 4

#guard [(ROS.ROS_155_R, 3), (ROS.ROS_156_Y, 2), (ROS.ROS_157_B, 1)].all
  fun (card, count) => dirge card count == some true

private def inkCloak : Option Bool := do
  let card := ROS.ROS_164
  let (s, source) ← placeCard (board [card, aura, falseSigil, sigil]) payer .chest card
  let (s, _) ← placeCard s payer .permanent aura
  let (s, _) ← placeCard s payer .permanent falseSigil
  let (s, _) ← placeCard s opponent .permanent sigil
  let (ready, own) ← placeCard s payer .permanent sigil
  let activation := act (.activateAbility source 0)
  let paid ← runActions ready [activation]
  let rewarded ← runActions paid passBoth
  return !(legalActions s).contains activation && (legalActions ready).contains activation &&
    (paid.locate source).isNone && (paid.poolOf payer).resources == 8 &&
    (rewarded.poolOf payer).resources == 9 && rewarded.locate own == some (.player payer .permanent)

#guard inkCloak == some true

private def tutor : Option Bool := do
  let card := ROS.ROS_218_B
  let deck := Zone.player payer .deck
  let (s, casting) ← placeInHand (board [card, filler, instantCard, lightning]) payer card
  let emptyResolving ← play s casting
  let empty ← runActions emptyResolving [⟨.chance, .shuffleOrder []⟩]
  let (s, first) ← placeCard s payer .deck filler
  let (s, selected) ← placeCard s payer .deck instantCard
  let (s, third) ← placeCard s payer .deck lightning
  let searching ← play s casting
  let choose := act (.pickShuffleCard (some selected))
  let confirm := act (.pickShuffleCard none)
  let shuffling ← runActions searching [choose, confirm]
  let done ← runActions shuffling [⟨.chance, .shuffleOrder [first, third]⟩]
  return !(legalActions searching).contains confirm && shuffling.pending.head? == some (.chanceShuffle deck) &&
    done.zone deck == [first, third] &&
    (done.zone (.player payer .graveyard)).any (fun id => (done.cardDefOf? id).any (·.id == instantCard.id)) &&
    (done.poolOf payer).actionPoints == 4 && (empty.poolOf payer).actionPoints == 4

#guard tutor == some true

private def calming : Option Bool := do
  let card := ROS.ROS_249
  let (s, source) ← placeCard (board [card, filler, aura]) payer .chest card
  let (s, plain) ← placeInHand s payer filler
  let (s, one) ← placeInHand s payer aura
  let (s, two) ← placeInHand s payer aura
  let prepared ← runActions s (act (.activateAbility source 0) :: passBoth)
  let unrelated ← play prepared plain
  let discounted ← play unrelated one
  let normal ← play discounted two
  return (prepared.locate source).isNone && (unrelated.poolOf payer).resources == 7 &&
    (discounted.poolOf payer).resources == 6 && (normal.poolOf payer).resources == 3 &&
    controlledPermanentCount normal payer aura.id == 2

#guard calming == some true

private def flutter : Option Bool := do
  let card := ROS.ROS_251
  let bolt : CardDef := {
    id := ⟨"fixture-damage-instant"⟩
    front := {
      name := "Fixture damage instant", types := [.instant]
      playEffect := some { body := .prim (.dealDamage .generic .controller (.const 2)) } } }
  let (s, source) ← placeCard (board [card, aura, filler, bolt]) payer .legs card
  let (s, one) ← placeInHand s payer aura
  let (s, two) ← placeInHand s payer aura
  let (s, plain) ← placeInHand s payer filler
  let (s, damage) ← placeInHand s payer bolt
  let struck ← play s damage
  let prepared ← resolveSingleTrigger struck
  let played ← play prepared one true
  return struck.lifeOf payer == 29 && (struck.locate source).isNone &&
    !(legalActions struck).contains (act (.playCard one true)) &&
    !(legalActions prepared).contains (act (.playCard plain true)) &&
    (legalActions prepared).contains (act (.playCard one true)) &&
    !(legalActions played).contains (act (.playCard two true)) &&
    (played.poolOf payer).actionPoints == 4 && (played.poolOf payer).resources == 5 &&
    controlledPermanentCount played payer aura.id == 1

#guard flutter == some true

end FabTest.RosettaUtilitySimulations

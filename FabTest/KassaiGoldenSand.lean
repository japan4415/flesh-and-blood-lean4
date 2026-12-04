module

import FabCards.HVY
import FabCards.DYN
import FabTest.CruSimulationFixtures
meta import FabCards.HVY
meta import FabCards.DYN
meta import FabTest.CruSimulationFixtures

namespace FabTest.KassaiGoldenSand

open Fab FabCards FabTest.CruSimulationFixtures

private def old := HVY.HVY_090
private def young := HVY.HVY_091
private def hood := HVY.HVY_099
private def gold := DYN.DYN_243
private def colored (name : String) (color : ColorStrip) : CardDef := {
  id := ⟨name⟩, front := {
    name, types := [.action], color := some color, cost := some { actionPoints := 1 } } }
private def red := colored "Kassai Red" .red
private def yellow := colored "Kassai Yellow" .yellow
private def blue := colored "Kassai Blue" .blue
private def weapon (name : String) (kind : Subtype) : CardDef := {
  id := ⟨name⟩, front := {
    name, types := [.weapon], subtypes := [kind], power := some 3,
    abilities := [.activated .action false { resources := 1, actionPoints := 1 } [] none true {
      body := .prim .weaponAttack }] } }
private def sword := weapon "Kassai Sword" .sword
private def club := weapon "Kassai Club" .club
private def attack : CardDef := {
  id := ⟨"Kassai Attack"⟩, front := {
    name := "Kassai Attack", types := [.action], subtypes := [.attack], power := some 2,
    cost := some { actionPoints := 1 }, keywords := [.goAgain] } }

private def board : GameState :=
  let s : GameState := {
    config := .ccDuel, cards := ⟨[old, young, hood, gold, red, yellow, blue, sword, club, attack]⟩
    active := some payer, turn := 3, phase := .actionPhase, turnOrder := [payer, opponent],
    pending := [.priority payer 0] }
  ((s.setLife payer 30).setLife opponent 30).setPool payer { actionPoints := 3, resources := 3 }

private def act (a : ActionKind) : Action := ⟨.player payer, a⟩
private def pick (id : Option ObjId) : Action := act (.pickShuffleCard id)
private def done : Action := ⟨.player opponent, .defendDone⟩

private def goldOnWeaponHit (hero : CardDef) : Option Bool := do
  let (s, heroId) ← placeCard board payer .hero hero
  let (s, blade) ← placeCard s payer .weapon sword
  let (s, strike) ← placeInHand s payer attack
  let (s, red1) ← placeCard s payer .graveyard red
  let (s, red2) ← placeCard s payer .graveyard red
  let (s, red3) ← placeCard s payer .graveyard red
  let (s, yellow1) ← placeCard s payer .graveyard yellow
  let insufficient := s
  let (s, yellow2) ← placeCard s payer .graveyard yellow
  let (s, blueCard) ← placeCard s payer .graveyard blue
  let activate := act (.activateAbility heroId 1)
  let choices ← runActions s [activate]
  let two ← runActions choices [pick (some red1), pick (some red2)]
  let paid ← runActions two [pick (some yellow1), pick (some yellow2), pick none]
  let ready ← runActions paid passBoth
  let mereAttack ← runActions ready
    ([act (.playCard strike)] ++ passBoth ++ passBoth ++ [done] ++ passBoth ++ passBoth ++ passBoth)
  let attacking ← runActions mereAttack ([act (.attackWeapon blade)] ++ passBoth ++ passBoth)
  let hit ← runActions attacking ([done] ++ passBoth ++ passBoth)
  let rewarded ← resolveSingleTrigger hit
  return hero.wfBool && (runActions insufficient [activate]).isNone &&
    (runActions choices [pick (some blueCard)]).isNone && (runActions two [pick (some red3)]).isNone &&
    (paid.zone (.player payer .banished)).length == 4 && (ready.poolOf payer).actionPoints == 3 &&
    (runActions ready [activate]).isNone && (mereAttack.zone (.player payer .permanent)).isEmpty &&
    (rewarded.zone (.player payer .permanent)).any (fun id => (rewarded.cardDefOf? id).any (·.id == gold.id))

private def swordDiscount : Option Bool := do
  let (s, _) ← placeCard board payer .hero old
  let (s, blade) ← placeCard s payer .weapon sword
  let (s, blunt) ← placeCard s payer .weapon club
  let (s, _) ← placeCard s payer .deck blue
  let (drawn, events) := drawOne s payer
  let after := { drawn with drewCardThisTurn := if events.isEmpty then [] else [payer] }
  return nextWeaponAttackResourceCost s payer blade 1 == 1 &&
    nextWeaponAttackResourceCost after payer blade 1 == 0 &&
    nextWeaponAttackResourceCost after payer blunt 1 == 1

private def hoodDrawsOnSwordHit : Option Bool := do
  let (s, _) ← placeCard board payer .hero young
  let (s, head) ← placeCard s payer .head hood
  let (s, blade) ← placeCard s payer .weapon sword
  let (s, redId) ← placeCard s payer .graveyard red
  let (s, yellowId) ← placeCard s payer .graveyard yellow
  let (s, _) ← placeCard s payer .deck blue
  let defending ← runActions s ([act (.attackWeapon blade)] ++ passBoth ++ passBoth)
  let reacting ← runActions defending ([done] ++ passBoth)
  let link ← reacting.combat.bind CombatChain.activeLink?
  let target ← link.attack
  let chosen ← runActions reacting [act (.activateAbility head 0 (some target))]
  let paid ← runActions chosen [pick (some redId), pick (some yellowId), pick none]
  let hit ← runActions paid (passBoth ++ passBoth)
  let drawn ← resolveSingleTrigger hit
  return hood.wfBool && (paid.zone (.player payer .head)).isEmpty &&
    (paid.zone (.player payer .banished)).length == 2 && (paid.poolOf payer).resources == 1 &&
    (drawn.zone (.player payer .hand)).length == 1

#guard goldOnWeaponHit old == some true
#guard goldOnWeaponHit young == some true
#guard swordDiscount == some true
#guard hoodDrawsOnSwordHit == some true

end FabTest.KassaiGoldenSand

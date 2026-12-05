module

import FabCards.DYN
import FabCards.ELE
import FabCards.HVY
import FabCards.MPW
import FabTest.CruSimulationFixtures
meta import FabCards.DYN
import FabCards.ELE
meta import FabCards.HVY
meta import FabCards.MPW
meta import FabTest.CruSimulationFixtures

namespace FabTest.WagerResponses

open Fab FabCards FabTest.CruSimulationFixtures

private def gold := DYN.DYN_243
private def galea := HVY.HVY_098
private def bluff := MPW.MPW_029_Y
private def donkey := MPW.MPW_042_B

private def sword : CardDef :=
  { id := ⟨"fixture-wager-response-sword"⟩
    front := {
      name := "Fixture wager sword", types := [.weapon], subtypes := [.sword, .oneHanded]
      power := some 3
      abilities := [.activated .action true { actionPoints := 1 } [] none false { body := .prim .weaponAttack }] } }

private def arsenalCard : CardDef :=
  { id := ⟨"fixture-wager-response-arsenal"⟩
    front := { name := "Fixture wager arsenal", types := [.action] } }

private def initial (extra : List CardDef) : GameState :=
  let s : GameState := {
    config := .ccDuel, cards := ⟨extra ++ [gold, galea, bluff, donkey, sword, arsenalCard]⟩
    active := some payer, turnOrder := [payer, opponent], turn := 6, phase := .actionPhase
    pending := [.priority payer 0] }
  ((s.setLife payer 40).setLife opponent 40).setPool payer { resources := 10, actionPoints := 6 }

private def act (kind : ActionKind) : Action := ⟨.player payer, kind⟩
private def other (kind : ActionKind) : Action := ⟨.player opponent, kind⟩

private def reaction (s : GameState) (weapon : ObjId) : Option GameState := do
  let defending ← runActions s (act (.attackWeapon weapon) :: passBoth ++ passBoth)
  runActions defending (other .defendDone :: passBoth)

private def bet (hero : CardDef) (pays : Bool) : Option Bool := do
  let (s, _) ← placeCard (initial [hero]) payer .hero hero
  let (s, weapon) ← placeCard s payer .weapon sword
  let (s, held) ← placeInHand s payer donkey
  let responding ← reaction s weapon
  let wagered ← runActions responding (act (.playCard held) :: passBoth)
  let choosing ← resolveSingleTrigger wagered
  let resolved ← runActions choosing [act (.pickMay pays)]
  let link ← resolved.combat.bind CombatChain.activeLink?
  return hero.front.wfBool && link.pendingWagers.length == 1 &&
    linkAttackPower resolved link == (if pays then 5 else 4) &&
    linkHasKeyword resolved link .overpower == pays &&
    (resolved.poolOf payer).resources == (wagered.poolOf payer).resources - (if pays then 2 else 0)

#guard [HVY.HVY_045, HVY.HVY_046].all fun hero => bet hero false == some true && bet hero true == some true

private def sacrifice : Option Bool := do
  let (s, gear) ← placeCard (initial []) payer .head galea
  let (s, weapon) ← placeCard s payer .weapon sword
  let responding ← reaction s weapon
  let link ← responding.combat.bind CombatChain.activeLink?
  let target ← link.attack
  let wagered ← runActions responding (act (.activateAbility gear 0 (some target)) :: passBoth)
  let hit ← runActions wagered passBoth
  let resolved ← resolveSingleTrigger hit
  return galea.front.wfBool && responding.locate gear == some (.player payer .head) &&
    resolved.locate gear == none && resolved.lifeOf opponent == 37 && resolved.controlledGoldCount payer == 1

#guard sacrifice == some true

private def destroysWinnerArsenal : Option Bool := do
  let (s, _) ← placeCard (initial [ELE.ELE_213]) payer .head ELE.ELE_213
  let (s, weapon) ← placeCard s payer .weapon sword
  let (s, first) ← placeCard s payer .arsenal arsenalCard
  let (s, second) ← placeCard s payer .arsenal arsenalCard
  let (s, opposingArsenal) ← placeCard s opponent .arsenal arsenalCard
  let (s, held) ← placeInHand s payer donkey
  let responding ← reaction s weapon
  let wagering ← runActions responding (act (.playCard held) :: passBoth)
  let hit ← runActions wagering passBoth
  let choosing ← resolveSingleTrigger hit
  let settled ← runActions choosing [act (.pickMode 0)]
  return donkey.front.wfBool && settled.zone (.player opponent .arsenal) == [opposingArsenal] &&
    settled.zone (.player payer .arsenal) == [first] && settled.locate second == none

#guard destroysWinnerArsenal == some true

private def grantsIntellect : Option Bool := do
  let (s, weapon) ← placeCard (initial [HVY.HVY_051]) payer .weapon sword
  let (s, funding) ← placeCard s payer .weapon HVY.HVY_051
  let (s, held) ← placeInHand s payer bluff
  let played ← runActions s ([act (.playCard held), act (.pickMay true), act (.pickObjectTarget funding)] ++ passBoth)
  let waiting ← runActions played (act (.attackWeapon weapon) :: passBoth)
  let wagered ← resolveSingleTrigger waiting
  let link ← wagered.combat.bind CombatChain.activeLink?
  let opened ← runActions wagered passBoth
  let hit ← runActions opened (other .defendDone :: passBoth ++ passBoth)
  let paid ← resolveSingleTrigger hit
  return bluff.front.wfBool && paid.locate funding == none &&
    linkAttackPower wagered link == 6 && paid.activeEffects.any (fun effect =>
      effect.op == .addIntellect 1 && effect.duration == .nextEndPhase)

#guard grantsIntellect == some true

private def wagerWinPermanent : CardDef :=
  { id := ⟨"fixture-wager-win-permanent"⟩
    front := {
      name := "Fixture wager-win permanent", types := [.token], subtypes := [.item]
      abilities := [.triggered .onWagerWin false none none { body := .prim (.destroy .self_) }] } }

private def triggersOnWagerWin : Option Bool := do
  let (s, gear) ← placeCard (initial [wagerWinPermanent]) payer .permanent wagerWinPermanent
  let (s, weapon) ← placeCard s payer .weapon sword
  let (s, funding) ← placeCard s payer .head galea
  let responding ← reaction s weapon
  let link ← responding.combat.bind CombatChain.activeLink?
  let target ← link.attack
  let wagered ← runActions responding (act (.activateAbility funding 0 (some target)) :: passBoth)
  let hit ← runActions wagered passBoth
  let prize ← resolveSingleTrigger hit
  let fired ← resolveSingleTrigger prize
  return fired.locate gear == none && fired.controlledGoldCount payer == 1

#guard triggersOnWagerWin == some true

#guard (match wagerPrizeEffect (initial []) ⟨0⟩ payer payer opponent .searchDeckToTop with
  | .prim (.searchDeckToTop (.seated chooser) .any) => chooser == payer
  | _ => false)

end FabTest.WagerResponses

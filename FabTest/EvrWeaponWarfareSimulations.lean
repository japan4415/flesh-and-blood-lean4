module

import FabCards.EVR
import FabCards.MON
import FabTest.CruSimulationFixtures
meta import FabCards.EVR
meta import FabCards.MON
meta import FabTest.CruSimulationFixtures

namespace FabTest.EvrWeaponWarfareSimulations

open Fab FabTest.CruSimulationFixtures
open FabCards.EVR

private def board (cards : List CardDef) : GameState :=
  let start : GameState :=
    { config := .ccDuel, cards := ⟨cards⟩, turn := 3, active := some payer,
      turnOrder := [payer, opponent], phase := .actionPhase, pending := [.priority payer 0] }
  ((start.setLife payer 40).setLife opponent 40).setPool payer { resources := 9, actionPoints := 5 }

private def sword (label : String) : CardDef :=
  { id := ⟨label⟩
    front := { name := label, types := [.weapon], subtypes := [.sword], power := some 2,
               abilities := [FabCards.WTR.weaponAttackAbility 1] } }

private def action (label : String) (power : Int) (attack : Bool := true) : CardDef :=
  { id := ⟨label⟩
    front := { name := label, types := [.action], subtypes := if attack then [.attack] else [],
               power := some power, defense := some 8, cost := some { actionPoints := 1 } } }

private def counterCount (s : GameState) (id : ObjId) : Nat :=
  ((s.obj? id).map (·.counterCount .plusOnePower)).getD 0

private def announce (s : GameState) (weapon : ObjId) : Option GameState :=
  runActions s (⟨.player payer, .attackWeapon weapon⟩ :: passBoth)

private def defend (s : GameState) : Option GameState := runActions s passBoth

private def finishAttack (s : GameState) : Option GameState :=
  runActions s (⟨.player opponent, .defendDone⟩ :: (passBoth ++ passBoth ++ passBoth))

private def oath : Option Bool := do
  let first := sword "Test first weapon for Oath"
  let second := sword "Test second weapon for Oath"
  let (equipped, one) ← placeCard (board [EVR_056_R, first, second]) payer .weapon first
  let (equipped, two) ← placeCard equipped payer .weapon second
  let (ready, card) ← placeInHand equipped payer EVR_056_R
  let pending ← runActions ready (⟨.player payer, .playCard card⟩ :: passBoth)
  let paid ← runActions pending [⟨.player payer, .attackWeapon one⟩]
  let firstAttack ← runActions paid passBoth
  let buffed ← resolveSingleTrigger firstAttack
  let defending ← defend buffed
  let link1 ← defending.combat.bind CombatChain.activeLink?
  let between ← finishAttack defending
  let secondAttack ← announce between two
  let buffed2 ← resolveSingleTrigger secondAttack
  let defending2 ← defend buffed2
  let link2 ← defending2.combat.bind CombatChain.activeLink?
  let closed ← finishAttack defending2
  let settled := (closeCombatChainStep closed).1
  let (awaiting, _) ← (advance 64 (beginEndPhase settled payer []) []).toOption
  let [trigger] ← some awaiting.pendingTriggers | none
  let finished ← runActions awaiting [⟨.player payer, .pickTriggerStart payer⟩, ⟨.player payer, .pickTrigger trigger.id⟩]
  return paid.pendingTriggers.isEmpty && counterCount paid one == 0 &&
    linkAttackPower defending link1 == 3 && linkAttackPower defending2 link2 == 3 &&
    counterCount settled one == 1 && counterCount settled two == 1 &&
    counterCount finished one == 0 && counterCount finished two == 0

#guard oath == some true

private def shimmers : Option Bool := do
  let iris := FabCards.MON.MON_088
  let token := FabCards.MON.MON_104
  let (armed, _) ← placeCard (board [iris, token, EVR_140_B]) payer .weapon iris
  let (withAura, source) ← placeCard armed payer .permanent EVR_140_B
  let ready := createTokens withAura payer token.id 2
  let [first, second] ← some ((ready.zone (.player payer .permanent)).filter (· != source)) | none
  let staged ← announce ready first
  let buffed ← resolveSingleTrigger staged
  let defending ← defend buffed
  let link1 ← defending.combat.bind CombatChain.activeLink?
  let between ← finishAttack defending
  let staged2 ← announce between second
  let defending2 ← defend staged2
  let link2 ← defending2.combat.bind CombatChain.activeLink?
  return staged.pendingTriggers.length == 1 && staged2.pendingTriggers.isEmpty &&
    counterCount buffed first == 1 && counterCount defending2 second == 0 &&
    linkAttackPower defending link1 == 5 && linkAttackPower defending2 link2 == 4

#guard shimmers == some true

private def amulet (handCount : Nat) (rewardAttack : Bool) : Option Bool := do
  let strike := action "Test attack targeted by Amulet" 3
  let top := action "Test top card banished by Amulet" 2 rewardAttack
  let start := board [EVR_176_Y, strike, top]
  let (withAmulet, amulet) ← placeCard start payer .permanent EVR_176_Y
  let (decked, _) ← placeCard withAmulet payer .deck top
  let extras ← (List.range handCount).foldlM (fun s _ => (placeInHand s payer strike).map Prod.fst) decked
  let (ready, attack) ← placeInHand extras payer strike
  let defending ← runActions ready (⟨.player payer, .playCard attack⟩ :: (passBoth ++ passBoth))
  let link ← defending.combat.bind CombatChain.activeLink?
  let attackObj ← link.attack
  let reacting ← runActions defending (⟨.player opponent, .defendDone⟩ :: passBoth)
  let activate : Action := ⟨.player payer, .activateAbility amulet 0 (some attackObj)⟩
  let legal := (legalActions reacting).contains activate
  if handCount < 4 then return !legal
  let granted ← runActions reacting (activate :: passBoth)
  let dealt ← runActions granted passBoth
  let banished ← resolveSingleTrigger dealt
  let id ← (banished.zone (.player payer .banished)).head?
  return legal && (banished.cardDefOf? id).any (·.id == top.id) &&
    banished.locate amulet == none && hasBanishedPlayPermission banished payer id == rewardAttack

#guard [3, 4].all fun count => [true, false].all fun attack => amulet count attack == some true

private def warfare (amount : Nat) (arcane : Bool) : Option Bool := do
  let strike := action "Test Warfare strike" amount
  let spell := action "Test Warfare spell" 0 false
  let spell := { spell with front := { spell.front with
    playEffect := some { body := .prim (.dealDamage .arcane .opposingHero (.const amount)) } } }
  let (withTalisman, talisman) ← placeCard (board [EVR_193_Y, strike, spell]) payer .permanent EVR_193_Y
  let (stocked, _) ← placeCard withTalisman payer .arsenal strike
  let (opposed, _) ← placeCard stocked opponent .arsenal strike
  let (ready, source) ← placeInHand opposed payer (if arcane then spell else strike)
  let actions := ⟨.player payer, .playCard source⟩ :: passBoth
  let window ← if arcane then runActions ready actions else
    runActions ready (actions ++ passBoth ++ [⟨.player opponent, .defendDone⟩] ++ passBoth ++ passBoth)
  let fires := amount == 2
  let resolved ← if fires then resolveSingleTrigger window else some window
  return window.pendingTriggers.length == (if fires then 1 else 0) &&
    resolved.lifeOf opponent == (40 - amount) &&
    (resolved.zone (.player payer .arsenal)).isEmpty == fires &&
    (resolved.zone (.player opponent .arsenal)).isEmpty == fires && (resolved.locate talisman).isNone == fires

#guard [1, 2, 3].all fun amount => [true, false].all fun arcane => warfare amount arcane == some true

end FabTest.EvrWeaponWarfareSimulations

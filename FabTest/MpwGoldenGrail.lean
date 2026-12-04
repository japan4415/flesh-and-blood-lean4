module

import FabCards.MPW
import FabCards.DYN
import FabTest.CruSimulationFixtures
meta import FabCards.MPW
meta import FabCards.DYN
meta import FabTest.CruSimulationFixtures

namespace FabTest.MpwGoldenGrail

open Fab FabCards FabTest.CruSimulationFixtures

private def grail := MPW.MPW_007
private def gold := DYN.DYN_243
private def board : GameState :=
  let s : GameState := {
    config := .ccDuel, cards := ⟨[grail, gold]⟩
    active := some payer, turn := 4, phase := .actionPhase, turnOrder := [payer, opponent],
    pending := [.priority payer 0] }
  ((s.setLife payer 30).setLife opponent 30).setPool payer { actionPoints := 1, resources := 2 }

private def act (a : ActionKind) : Action := ⟨.player payer, a⟩

private def wager (s : GameState) : Option (GameState × ChainLink) := do
  let initial ← s.combat.bind CombatChain.activeLink?
  let attack ← initial.attack
  let (s, _) ← (advance 64 { s with
    pending := .run payer attack false [] [.prim (.wager .currentAttack (.tokens []))] :: s.pending } []).toOption
  let link ← s.combat.bind CombatChain.activeLink?
  some (s, link)

private def native (useGold : Bool) : Option Bool := do
  let (s, blade) ← placeCard board payer .weapon grail
  let (s, token) ← addObject s (.player payer .permanent) (enteringToken s payer gold.id false) .top
  let beforeWager ← runActions s ([act (.attackWeapon blade), act (.pickMay useGold)] ++
    (if useGold then [act (.pickObjectTarget token)] else []) ++ passBoth)
  let initial ← beforeWager.combat.bind CombatChain.activeLink?
  let (after, link) ← wager beforeWager
  return grail.wfBool && linkAttackPower beforeWager initial == 3 && linkAttackPower after link == 4 &&
    (after.poolOf payer).resources == (if useGold then 2 else 0) &&
    (after.poolOf payer).actionPoints == 0 && after.activatedThisTurn.contains (blade, 0) &&
    after.locate token == (if useGold then none else some (.player payer .permanent))

private def generated : Option Bool := do
  let (s, blade) ← placeCard board payer .weapon grail
  let proxy : Object := {
    kind := .attackProxy blade (some (weaponProxyLki s blade payer)), owner := payer, controller := payer,
    timestamp := ⟨s.nextTimestamp⟩ }
  let (stacked, layer) ← addObject s .stack proxy .top
  let (entered, _) ← (advance 64 { stacked with pending := [.combatStep .attack layer] } []).toOption
  let (s, link) ← wager entered
  return link.wageredAttacks.length == 1 && linkAttackPower s link == 3 && s.activatedThisTurn.isEmpty

#guard native true == some true
#guard native false == some true
#guard generated == some true

end FabTest.MpwGoldenGrail

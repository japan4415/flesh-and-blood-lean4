module

import FabCards.OMN
import FabCards.SEA
import FabTest.CruSimulationFixtures
meta import FabCards.OMN
meta import FabCards.SEA
meta import FabTest.CruSimulationFixtures

namespace FabTest.DiscardAndBladeEffects

open Fab FabCards FabTest.CruSimulationFixtures

private def plain := WTR.WTR_203_R

private def board (cards : List CardDef) : GameState :=
  let initial : GameState :=
    { config := .ccDuel, cards := ⟨plain :: cards⟩, active := some payer, turn := 4,
      turnOrder := [payer, opponent], phase := .actionPhase, pending := [.priority payer 0] }
  ((initial.setLife payer 40).setLife opponent 40).setPool payer { actionPoints := 2, resources := 10 }

private def play (id : ObjId) : Action := ⟨.player payer, .playCard id⟩

private def payment (present accept onDefense : Bool) : Option Bool := do
  let card := if onDefense then SEA.AGB_004 else OMN.OMN_149_R
  let player := if onDefense then opponent else payer
  let matching : CardDef :=
    { id := ⟨"discard-blade-payment"⟩
      front := { name := "Fixture payment", types := if onDefense then [.action] else [.instant],
                 keywords := if onDefense then [.wateryGrave] else [] } }
  let (s, id) ← placeCard (board [card, matching, OMN.OMN_203]) player (if onDefense then .head else .hand) card
  let (s, spare) ← placeInHand s player plain
  let (s, aboard) ← placeCard s player (if present then .hand else .deck) matching
  let (s, _) ← placeCard s player .deck plain
  let triggered ← if onDefense then do
      let (s, attack) ← placeInHand s payer plain
      runActions s (play attack :: passBoth ++ passBoth ++
        [⟨.player opponent, .defendCard id⟩, ⟨.player opponent, .defendDone⟩])
    else runActions s (play id :: passBoth)
  let offered ← resolveSingleTrigger triggered
  let answer : Action := ⟨.player player, .pickMay accept⟩
  let (done, filtered) ← if !present then some (offered, true) else do
    let picked ← runActions offered [answer]
    if !accept then some (picked, true) else do
      let wrong : Action := ⟨.player player, .pickDiscardCard spare⟩
      let paid ← runActions picked [⟨.player player, .pickDiscardCard aboard⟩]
      some (paid, !(legalActions picked).contains wrong)
  let succeeded := present && accept
  let reward := if onDefense then done.drewCardThisTurn.contains player
    else controlledPermanentCount done player OMN.OMN_203.id == 1 &&
      (done.combat.bind CombatChain.activeLink?).any fun link => linkHasKeyword done link .goAgain
  return card.wfBool && filtered && (legalActions offered).contains answer == present &&
    reward == succeeded && (done.locate aboard).isNone == succeeded

#guard [true, false].all fun defense => [true, false].all fun present => [true, false].all fun accept =>
  payment present accept defense == some true

private def bladeMode (dagger stealth : Bool) : Option Bool := do
  let card := HNT.HNT_051_R
  let striker : CardDef :=
    { id := ⟨"discard-blade-striker"⟩
      front := { name := "Fixture strike", types := if dagger then [.weapon] else [.action],
                 subtypes := if dagger then [.dagger, .oneHanded] else [.attack],
                 power := some 3, keywords := if stealth then [.stealth] else [],
                 abilities := if dagger then [WTR.weaponAttackAbility 0] else [],
                 cost := some { actionPoints := 1 } } }
  let (s, attack) ← placeCard (board [card, striker]) payer (if dagger then .weapon else .hand) striker
  let (s, reaction) ← placeInHand s payer card
  let action := if dagger then Action.mk (.player payer) (.attackWeapon attack) else play attack
  let window ← runActions s (action :: passBoth ++ passBoth ++ [⟨.player opponent, .defendDone⟩] ++ passBoth)
  if !dagger && !stealth then return !(legalActions window).contains (play reaction)
  let modes ← runActions window [play reaction]
  let mode := if dagger then 0 else 1
  let choose (index : Nat) : Action := ⟨.player payer, .pickMode index⟩
  let buffed ← runActions modes (choose mode :: passBoth)
  let link ← buffed.combat.bind CombatChain.activeLink?
  let dealt ← runActions buffed passBoth
  let marked ← if dagger then some dealt else resolveSingleTrigger dealt
  return card.wfBool && !(legalActions modes).contains (choose (1 - mode)) &&
    linkAttackPower buffed link == 6 && isPlayerMarked marked opponent == !dagger

#guard bladeMode true false == some true && bladeMode false true == some true &&
  bladeMode false false == some true

end FabTest.DiscardAndBladeEffects

module

import FabCards.ELE
import FabCards.EVR
import FabCards.UPR
import FabTest.CruSimulationFixtures
meta import FabCards.ELE
meta import FabCards.EVR
meta import FabCards.UPR
meta import FabTest.CruSimulationFixtures

/-! # Tales of Aria Frostbite payment windows and lifetime -/

namespace FabTest.EleFrostbiteSimulations

open Fab FabTest.CruSimulationFixtures

private def frost := FabCards.ELE.ELE_111

private def tokens (state : GameState) : List ObjId :=
  (state.zone (.player payer .permanent)).filter fun id => (state.cardDefOf? id).any (·.id == frost.id)

private def board (otherCards : List CardDef) (count : Nat) : GameState :=
  let initial : GameState :=
    { config := GameConfig.ccDuel, cards := ⟨frost :: otherCards⟩, turn := 3, active := some payer
      turnOrder := [payer, opponent], phase := .actionPhase, pending := [.priority payer 0] }
  let funded := ((initial.setLife payer 30).setLife opponent 30).setPool payer { resources := 8, actionPoints := 1 }
  let ready := funded.setPool opponent { resources := 2 }
  createTokens ready payer frost.id count

private def stack (state : GameState) (turnPlayer : PlayerId) : Option GameState :=
  let choices := state.pendingTriggers.map fun trigger => Action.mk (.player payer) (.pickTrigger trigger.id)
  if choices.isEmpty then some state else
    runActions state (⟨.player turnPlayer, .pickTriggerStart payer⟩ :: choices)

private def spell : CardDef :=
  { id := ⟨"simulation-frost-taxes-instant"⟩
    front := { name := "Test instant during a Frostbite trigger", types := [.instant],
               cost := some { resources := 1 }, playEffect := some { body := .nop } } }

-- ELE111 still increases costs while its destruction layers are pending.
-- Failed payment leaves the tokens in play. Another hero pays the base cost.
private def responses (count : Nat) : Option Bool := do
  let (withFirst, first) ← placeInHand (board [spell] count) payer spell
  let (withSecond, second) ← placeInHand withFirst payer spell
  let (withThird, third) ← placeInHand withSecond payer spell
  let (ready, rival) ← placeInHand withThird opponent spell
  let play (player : PlayerId) (id : ObjId) : Action := ⟨.player player, .playCard id⟩
  let failed ← runActions (ready.setPool payer {}) [play payer first]
  let otherPriority := { ready with pending := [.priority opponent 0] }
  let otherPlayer ← runActions otherPriority [play opponent rival]
  let paidFirst ← runActions ready [play payer first]
  let waits ← stack paidFirst payer
  let paidSecond ← runActions waits [play payer second]
  let layers ← stack paidSecond payer
  let resolved ← runActions layers ((List.replicate (2 * count + 2) passBoth).flatten)
  let thirdPaid ← runActions resolved [play payer third]
  return tokens failed == tokens ready && failed.locate first == some (.player payer .hand) &&
    failed.pendingTriggers.isEmpty && (otherPlayer.poolOf opponent).resources == 1 &&
    otherPlayer.pendingTriggers.isEmpty && (tokens waits).length == count && paidFirst.pendingTriggers.length == count &&
    paidSecond.pendingTriggers.length == count && (layers.zone .stack).length == 2 * count + 2 &&
    (paidFirst.poolOf payer).resources == 7 - count && (paidSecond.poolOf payer).resources == 6 - 2 * count &&
    (tokens resolved).isEmpty && thirdPaid.pendingTriggers.isEmpty &&
    (thirdPaid.poolOf payer).resources == 5 - 2 * count

#guard [1, 2].all fun count => responses count == some true

-- Declaring a defending card is free and is distinct from playing a card.
private def defendWithoutPayment : Option Bool := do
  let attack : CardDef :=
    { id := ⟨"simulation-frostbite-incoming-attack"⟩
      front := { name := "Test attack against a taxed hero", types := [.action], subtypes := [.attack]
                 power := some 4, defense := some 1, cost := some { actionPoints := 1 } } }
  let initial := (board [attack] 2).setPool payer {}
  let opposingTurn := { initial with active := some opponent, pending := [.priority opponent 0] }
  let (holding, source) ← placeInHand (opposingTurn.setPool opponent { actionPoints := 1 }) opponent attack
  let (ready, wall) ← placeInHand holding payer attack
  let rival := passBoth.reverse
  let defending ← runActions ready (⟨.player opponent, .playCard source⟩ :: (rival ++ rival))
  let blocked ← runActions defending [⟨.player payer, .defendCard wall⟩]
  let damaged ← runActions blocked (⟨.player payer, .defendDone⟩ :: (rival ++ rival))
  return tokens damaged == tokens ready && damaged.pendingTriggers.isEmpty &&
    damaged.poolOf payer == {} && damaged.lifeOf payer == 27

#guard defendWithoutPayment == some true

-- ELE111 also applies to activated abilities, using live permanents when
-- paying. The phase boundary destroys the remaining token at its owner's end.
private def activationAndEnd (count : Nat) : Option Bool := do
  let tool : CardDef :=
    { id := ⟨"simulation-frost-tax-on-activation"⟩
      front := { name := "Test taxed activated equipment", types := [.equipment], subtypes := [.head],
                 abilities := [.activated .instant true { resources := 1 } [] none false { body := .nop }] } }
  let (ready, equip) ← placeCard (board [tool, spell] count) payer .head tool
  let action : Action := ⟨.player payer, .activateAbility equip 0 none⟩
  let paid ← runActions ready [action]
  let layer ← (paid.zone .stack).head?
  let activationPaid := (paid.layerMeta.get? layer.n).any (fun info => info.activationPayment.isNone)
  let stacked ← stack paid payer
  let consumed ← runActions stacked ((List.replicate (count + 1) passBoth).flatten)
  let theirEnd := { ready with active := some opponent, pending := [.endPhaseStart opponent] }
  let (passed, _) ← (advance 64 theirEnd []).toOption
  let (ourEnd, _) ← (advance 64 { ready with pending := [.endPhaseStart payer] } []).toOption
  let expired ← stack ourEnd payer
  return activationPaid && paid.activatedThisTurn.contains (equip, 0) &&
    (paid.poolOf payer).resources == 7 - count && paid.pendingTriggers.length == count &&
    (tokens consumed).isEmpty && (tokens passed).length == count &&
    ourEnd.pendingTriggers.length == count && (tokens expired).isEmpty

#guard [1, 2].all fun count => activationAndEnd count == some true

private def arctic (card : CardDef) (target : PlayerId) (amount : Nat) : Option Bool := do
  let (s, source) ← placeInHand (board [card] 0) payer card
  let offered ← runActions s [⟨.player payer, .playCard source⟩]
  let choose : Action := ⟨.player payer, .pickHeroTarget target⟩
  let resolved ← runActions offered (choose :: passBoth)
  let other := if target == payer then opponent else payer
  return (legalActions offered).contains choose &&
    controlledPermanentCount resolved target frost.id == amount &&
    controlledPermanentCount resolved other frost.id == 0 &&
    paymentResourceSurcharge resolved target == amount

#guard [(FabCards.UPR.UPR_144_R, 3), (FabCards.UPR.UPR_145_Y, 2), (FabCards.UPR.UPR_146_B, 1)].all
  fun (card, amount) => arctic card payer amount == some true && arctic card opponent amount == some true

private def arcticHit (attack frozenDefense : CardDef) (defend : Bool) : Option Bool := do
  let (withAttack, source) ← placeInHand (board [attack, frozenDefense] 0) payer attack
  let (s, shield) ← placeCard withAttack opponent .weapon frozenDefense
  let defending ← runActions s (⟨.player payer, .playCard source⟩ :: (passBoth ++ passBoth))
  let blocks := if defend then [⟨.player opponent, .defendCard shield⟩] else []
  let relevant := if defend then [] else passBoth ++ passBoth
  let waiting ← runActions defending (blocks ++ (⟨.player opponent, .defendDone⟩ :: relevant))
  let [trigger] ← some waiting.pendingTriggers | none
  let ready ← runActions waiting [⟨.player payer, .pickTriggerStart payer⟩,
    ⟨.player trigger.controller, .pickTrigger trigger.id⟩]
  let resolved ← runActions ready passBoth
  let chilled := if defend then payer else opponent
  let unaffected := if defend then opponent else payer
  return paymentResourceSurcharge resolved chilled == 1 &&
    controlledPermanentCount resolved chilled frost.id == 1 &&
    controlledPermanentCount resolved unaffected frost.id == 0

#guard [FabCards.ELE.ELE_157_R, FabCards.ELE.ELE_158_Y, FabCards.ELE.ELE_159_B].all fun card =>
  arcticHit card FabCards.EVR.EVR_018 false == some true

private def plainAttack : CardDef :=
  { id := ⟨"frostbite-stalagmite-test-attack"⟩
    front := { name := "Attack fixture", types := [.action], subtypes := [.attack]
               cost := some { actionPoints := 1 }, power := some 5 } }

#guard arcticHit plainAttack FabCards.EVR.EVR_018 true == some true

private def weaponTriggers : Option Bool := do
  let weapon := FabCards.WTR.WTR_115
  let (s, source) ← placeCard (board [weapon] 2) payer .weapon weapon
  let paid ← runActions s [⟨.player payer, .attackWeapon source⟩]
  let locked := (paid.poolOf payer).resources == 5 && paid.pendingTriggers.length == 2
  let ready ← stack paid payer
  let resolved ← runActions ready (passBoth ++ passBoth)
  return locked && (tokens resolved).isEmpty && (resolved.poolOf payer).resources == 5

#guard weaponTriggers == some true

end FabTest.EleFrostbiteSimulations

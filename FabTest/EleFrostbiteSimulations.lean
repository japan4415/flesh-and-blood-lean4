module

import FabTest.CruSimulationFixtures
meta import FabTest.CruSimulationFixtures

/-! # Tales of Aria Frostbite payment windows and lifetime -/

namespace FabTest.EleFrostbiteSimulations

open Fab FabTest.CruSimulationFixtures

private def frost : CardDef :=
  let destroy : EffectDef := { body := .prim (.destroy .self_) }
  { id := ⟨"simulation-stacking-frost-taxes"⟩
    front := { name := "Test cost-increasing token", types := [.token], subtypes := [.aura],
               abilities := [.triggered (.onPlayCard .any) false none none destroy,
                 .triggered .onStartOfEndPhase false none none destroy] } }

private def tokens (state : GameState) : List ObjId :=
  (state.zone (.player payer .permanent)).filter fun id => (state.cardDefOf? id).any (·.id == frost.id)

private def board (otherCards : List CardDef) (count : Nat) : GameState :=
  let initial : GameState :=
    { config := GameConfig.ccDuel, cards := ⟨frost :: otherCards⟩, turn := 3, active := some payer
      turnOrder := [payer, opponent], phase := .actionPhase, pending := [.priority payer 0] }
  let funded := ((initial.setLife payer 30).setLife opponent 30).setPool payer { resources := 8, actionPoints := 1 }
  let ready := funded.setPool opponent { resources := 2 }
  (execPrim ready payer ⟨0⟩ [] (.createToken .controller frost.id count)).1

private def stack (state : GameState) (turnPlayer : PlayerId) : Option GameState :=
  let choices := state.pendingTriggers.map fun trigger => Action.mk (.player payer) (.pickTrigger trigger.id)
  if choices.isEmpty then some state else
    runActions state (⟨.player turnPlayer, .pickTriggerStart payer⟩ :: choices)

private def announce (state : GameState) (action : Action) :
    Option (GameState × List Event) := do
  let (announced, events) ← applyFrame state action
  let .playPayCost player layer arsenal mode base :: rest := announced.pending | none
  let surcharge := if player == payer then (tokens state).length else 0
  let cost := { base with resources := base.resources + surcharge }
  let marked := { announced with pending := .playPayCost player layer arsenal mode cost :: rest }
  (advance 64 marked events).toOption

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
  let (failed, _) ← announce (ready.setPool payer {}) (play payer first)
  let otherPriority := { ready with pending := [.priority opponent 0] }
  let (otherPlayer, _) ← announce otherPriority (play opponent rival)
  let (paidFirst, _) ← announce ready (play payer first)
  let waits ← stack paidFirst payer
  let (paidSecond, _) ← announce waits (play payer second)
  let layers ← stack paidSecond payer
  let resolved ← runActions layers ((List.replicate (2 * count + 2) passBoth).flatten)
  let (thirdPaid, _) ← announce resolved (play payer third)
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
  let (paid, _) ← announce ready action
  let layer ← (paid.zone .stack).head?
  let activationPaid := (paid.layerMeta.get? layer.n).any (fun info => info.activationPayment.isNone)
  let candidates := (tokens paid).map fun source =>
    let trigger : PendingTrigger :=
      { id := 0, source, controller := payer, sourceLki := captureLki paid source payer
        effect := .prim (.destroy .self_) }
    (trigger, false)
  let queued := if activationPaid then queueCardTriggers paid candidates else paid
  let (afterActivation, _) ← (advance 64 { queued with pending := .flushTriggers :: queued.pending } []).toOption
  let stacked ← stack afterActivation payer
  let consumed ← runActions stacked ((List.replicate (count + 1) passBoth).flatten)
  let theirEnd := { ready with active := some opponent, pending := [.endPhaseStart opponent] }
  let (passed, _) ← (advance 64 theirEnd []).toOption
  let (ourEnd, _) ← (advance 64 { ready with pending := [.endPhaseStart payer] } []).toOption
  let expired ← stack ourEnd payer
  return activationPaid && paid.activatedThisTurn.contains (equip, 0) &&
    (paid.poolOf payer).resources == 7 - count && afterActivation.pendingTriggers.length == count &&
    (tokens consumed).isEmpty && (tokens passed).length == count &&
    ourEnd.pendingTriggers.length == count && (tokens expired).isEmpty

#guard [1, 2].all fun count => activationAndEnd count == some true

end FabTest.EleFrostbiteSimulations

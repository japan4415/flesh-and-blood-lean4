module

import FabTest.CruSimulationFixtures
meta import FabTest.CruSimulationFixtures

/-! # Tales of Aria Ranger arsenal capacity and reload choices -/

namespace FabTest.EleClassRangerArsenalSimulations

open Fab FabTest.CruSimulationFixtures

private def board (cards : List CardDef) (active : PlayerId := payer) : GameState :=
  let initial : GameState :=
    { config := GameConfig.ccDuel, cards := ⟨cards⟩, turn := 3, active := some active
      turnOrder := [payer, opponent], phase := .actionPhase, pending := [.priority active 0] }
  ((initial.setLife payer 30).setLife opponent 30).setPool active { resources := 3, actionPoints := 2 }

private def play (id : ObjId) : Action := ⟨.player payer, .playCard id⟩

private def attack (label : String) (power : Int) (arrow : Bool) : CardDef :=
  { id := ⟨label⟩
    front := { name := label, types := [.action], subtypes := if arrow then [.attack, .arrow] else [.attack],
               power := some power, defense := some 2, cost := some { actionPoints := 1 } } }

private def bow : CardDef :=
  { id := ⟨"simulation-ranger-arsenal-bow"⟩
    front := { name := "Test bow for arsenal arrow", types := [.weapon], subtypes := [.bow, .twoHanded] } }

private def finish (state : GameState) : Option GameState :=
  runActions state (⟨.player opponent, .defendDone⟩ :: (passBoth ++ passBoth ++ passBoth ++ passBoth))

-- ELE219–ELE221 grant power to the next arrow while independently
-- offering reload, which uses an empty arsenal and can be declined.
private def overFlex (bonus : Int) (full reload : Bool) : Option Bool := do
  let arrows : CardFilter := { subtypes := [.arrow] }
  let body := Effect.seqL [.grant (.nextAttack arrows) (.addPower (.const bonus)) .thisTurn, .prim (.reload .controller)]
  let card : CardDef :=
    { id := ⟨"simulation-ranger-arrow-buff-with-reload"⟩
      front := { name := "Test setup that offers optional reload", types := [.action], keywords := [.goAgain],
                 defense := some 2, cost := some { resources := 1, actionPoints := 1 },
                 playEffect := some { body } } }
  let arrow := attack "Test eventual arrow" 2 true
  let plain := attack "Test non-arrow before the bonus" 2 false
  let (armed, _) ← placeCard (board [card, arrow, plain, bow]) payer .weapon bow
  let (holding, source) ← placeInHand armed payer card
  let (withAttack, early) ← placeInHand holding payer plain
  let zone := if full then ZoneKind.arsenal else .hand
  let (ready, first) ← placeCard withAttack payer zone arrow
  let choosing ← runActions ready (play source :: passBoth)
  let mustChoose := !full
  let withArrow ← if full then some choosing else
    runActions choosing [⟨.player payer, if reload then .arsenalPut first else .arsenalSkip⟩]
  let arsenal := Zone.player payer .arsenal
  let plainAttack ← runActions withArrow (play early :: (passBoth ++ passBoth))
  let preLink ← plainAttack.combat.bind CombatChain.activeLink?
  let closed ← finish plainAttack
  let loaded := full || reload
  let options := legalActions choosing
  let setupOK := options.contains ⟨.player payer, .arsenalSkip⟩ == mustChoose &&
    (withArrow.zone arsenal).length == (if loaded then 1 else 0) &&
    (withArrow.poolOf payer).resources == 2 && (withArrow.poolOf payer).actionPoints == 2 &&
    linkAttackPower plainAttack preLink == 2 && closed.activeEffects.length == 1
  if !loaded then return setupOK else
    let arrowId ← (closed.zone arsenal).head?
    let attacked ← runActions closed (play arrowId :: (passBoth ++ passBoth))
    let link ← attacked.combat.bind CombatChain.activeLink?
    return setupOK && link.playedFromArsenal && linkAttackPower attacked link == (2 + bonus).toNat &&
      (!full == (withArrow.obj? arrowId).any (·.faceDown)) && attacked.activeEffects.isEmpty

#guard [4, 3, 2].all fun bonus => [true, false].all fun full => [true, false].all fun reload =>
  overFlex bonus full reload == some true

-- ELE214 clears all arsenal cards, then puts a chosen hand card into the
-- now-vacant arsenal. The head equipment is sacrificed ahead of resolution.
private def hood (count : Nat) : Option Bool := do
  let card : CardDef :=
    { id := ⟨"simulation-ranger-resetting-arsenal"⟩
      front := { name := "Test head equipment resetting arsenal", types := [.equipment], subtypes := [.head],
                 defense := some 0, abilities := [.activated .instant false {} [{ cost := .destroySelf }] none false
                   { body := .nop }] } }
  let stored := attack "Test existing arsenal card" 2 true
  let fromHand := attack "Test card selected after clearing arsenal" 2 false
  let (equipped, source) ← placeCard (board [card, stored, fromHand]) payer .head card
  let (held, selected) ← placeInHand equipped payer fromHand
  let ready ← (List.replicate count stored).foldlM (fun state item => (placeCard state payer .arsenal item).map Prod.fst) held
  let activate : Action := ⟨.player payer, .activateAbility source 0 none⟩
  let paid ← runActions ready [activate]
  let layer ← (paid.zone .stack).head?
  let prior := paid.zone (.player payer .arsenal)
  let transfer := prior.map fun id => Effect.prim (.moveCard (.declared id) .hand .top false)
  let info ← paid.layerMeta.get? layer.n
  let updated := { paid with layerMeta := paid.layerMeta.insert layer.n { info with triggerEffect := some (.seqL transfer) } }
  let empty ← runActions updated passBoth
  let arsenal := Zone.player payer .arsenal
  let hand := Zone.player payer .hand
  let forced := { empty with pending := [.chooseArsenal payer] }
  let loaded ← runActions forced [⟨.player payer, .arsenalPut selected⟩]
  let [current] ← some (loaded.zone arsenal) | none
  return (paid.locate source).isNone && prior.length == count && (empty.zone arsenal).isEmpty &&
    (empty.zone hand).length == count + 1 && (loaded.zone hand).length == count &&
    (loaded.obj? current).any (·.faceDown) && (loaded.cardDefOf? current).any (·.id == fromHand.id) &&
    (loaded.zone (.player payer .graveyard)).length == 1 && (paid.poolOf payer).actionPoints == 2

#guard [0, 1, 2].all fun count => hood count == some true

-- ELE213 opens one more slot while a visible card remains. Its
-- destruction queues a separate layer that destroys the live arsenal.
private def horizon (faceUp : Bool) : Option Bool := do
  let equipment : CardDef :=
    { id := ⟨"simulation-face-up-arsenal-capacity-equipment"⟩
      front := { name := "Test Ranger head equipment increasing space", types := [.equipment], subtypes := [.head],
                 defense := some 2, keywords := [.bladeBreak] } }
  let attack := attack "Test attack breaking Ranger equipment" 4 false
  let payload : CardDef :=
    { id := ⟨"simulation-ranger-extra-slot-payload"⟩
      front := { name := "Test mostly face-down arsenal payload", types := [.action] } }
  let arsenal := Zone.player payer .arsenal
  let (equipped, id) ← placeCard (board [equipment, attack, payload] opponent) payer .head equipment
  let (first, original) ← placeCard equipped payer .arsenal payload
  let staged := updateSingleObject first original (fun obj => { obj with faceDown := !faceUp })
  let (withSecond, another) ← placeInHand staged payer payload
  let (withReserve, spare) ← placeInHand withSecond payer payload
  let (ready, threat) ← placeInHand withReserve opponent attack
  let canLoad (state : GameState) :=
    let extra := state.locate id == some (.player payer .head) &&
      (state.zone arsenal).any (fun obj => (state.obj? obj).any (fun card => !card.faceDown))
    (state.zone arsenal).length < (if extra then 2 else 1)
  let expanded ← if canLoad ready then do
    let option : DeckSearchChoice :=
      { destination := arsenal, reveal := false, mayFail := false, shuffleAfter := false, searchesDeck := false }
    let stage := { ready with pending := .chooseShuffleCards payer 1 [another] [] false (some option) :: ready.pending }
    let added ← runActions stage [⟨.player payer, .pickShuffleCard (some another)⟩, ⟨.player payer, .pickShuffleCard none⟩]
    let current ← (added.zone arsenal).head?
    some (updateSingleObject added current (fun obj => { obj with faceDown := true }))
    else some ready
  let (_, _, reloadFrames) := execPrim ready payer id [] (.reload .controller)
  let rival := passBoth.reverse
  let incoming ← runActions expanded (⟨.player opponent, .playCard threat⟩ :: (rival ++ rival))
  let defended ← runActions incoming [⟨.player payer, .defendCard id⟩]
  let damage ← runActions defended (⟨.player payer, .defendDone⟩ :: (rival ++ rival ++ rival))
  let beforeClose ← runActions damage [⟨.player opponent, .pass⟩]
  let (broken, es) ← (step 64 beforeClose ⟨.player payer, .pass⟩).toOption
  let event := es.any fun
    | .moved old _ .combatChain (.player owner .graveyard) => old == id && owner == payer
    | _ => false
  let outcome : PendingTrigger :=
    { id := 0, source := id, controller := payer, sourceLki := captureLki defended id payer
      effect := .prim (.destroyArsenal .controller) }
  let queued := if event then queueCardTriggers broken [(outcome, false)] else broken
  let (prompt, _) ← (advance 64 { queued with pending := .flushTriggers :: queued.pending } []).toOption
  let [triggered] ← some prompt.pendingTriggers | none
  let cleaned ← runActions prompt ([⟨.player opponent, .pickTriggerStart payer⟩, ⟨.player payer, .pickTrigger triggered.id⟩] ++ rival)
  return canLoad ready == faceUp && !canLoad expanded && reloadFrames.isEmpty &&
    (expanded.zone arsenal).length == (if faceUp then 2 else 1) &&
    event && (broken.locate id).isNone && broken.zone arsenal == expanded.zone arsenal &&
    (cleaned.zone arsenal).isEmpty && cleaned.locate spare == some (.player payer .hand) &&
    (cleaned.zone (.player payer .graveyard)).length == (if faceUp then 3 else 2)

#guard [true, false].all fun faceUp => horizon faceUp == some true

end FabTest.EleClassRangerArsenalSimulations

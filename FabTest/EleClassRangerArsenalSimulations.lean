module

import FabTest.CruSimulationFixtures
import FabCards.ARC
import FabCards.ELE
meta import FabTest.CruSimulationFixtures
meta import FabCards.ARC
meta import FabCards.ELE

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
  let horizon := FabCards.ELE.ELE_213
  let (equipped, source) ← placeCard (board [card, stored, fromHand, horizon]) payer .head card
  let equipped ← if count > 1 then
      (placeCard equipped payer .permanent horizon).map Prod.fst
    else some equipped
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

-- ELE213 grants one additional space while a card is face up, including
-- while the equipment is defending. Blade Break clears a zone before its
-- printed on-destroy trigger resolves and destroys the remaining card.
private def horizonBreak (faceUp : Bool) : Option Bool := do
  let equipment := FabCards.ELE.ELE_213
  let threatCard := attack "Test attack breaking Ranger equipment" 4 false
  let payload := attack "Test first arsenal card" 2 true
  let extra := attack "Test second arsenal card" 3 true
  let reserve := attack "Test unplaced hand card" 2 false
  let arsenal := Zone.player payer .arsenal
  let hand := Zone.player payer .hand
  let (equipped, id) ← placeCard (board [equipment, threatCard, payload, extra, reserve] opponent) payer .head equipment
  let (first, original) ← placeCard equipped payer .arsenal payload
  let staged := updateSingleObject first original (fun obj => { obj with faceDown := !faceUp })
  let (withSecond, another) ← placeInHand staged payer extra
  let (withReserve, spare) ← placeInHand withSecond payer reserve
  let (ready, threat) ← placeInHand withReserve opponent threatCard
  let endPlacement (state : GameState) :=
    (advance 64 { state with pending := .endPhaseArsenal payer :: state.pending } []).toOption.map Prod.fst
  let placing ← endPlacement ready
  let put : Action := ⟨.player payer, .arsenalPut another⟩
  let expanded ← if faceUp then runActions placing [put] else some placing
  let noMore ← endPlacement expanded
  let (_, _, reloadFrames) := execPrim ready payer id [] (.reload .controller)
  let rival := passBoth.reverse
  let incoming ← runActions expanded (⟨.player opponent, .playCard threat⟩ :: (rival ++ rival))
  let defended ← runActions incoming [⟨.player payer, .defendCard id⟩]
  let damage ← runActions defended (⟨.player payer, .defendDone⟩ :: (rival ++ rival ++ rival))
  let beforeClose ← runActions damage [⟨.player opponent, .pass⟩]
  let (broken, es) ← (step 64 beforeClose ⟨.player payer, .pass⟩).toOption
  let moved := es.any fun
    | .moved old _ .combatChain (.player owner .graveyard) => old == id && owner == payer
    | _ => false
  let cleared ← if faceUp then do
    let .chooseShuffleCards chooser 1 candidates [] false (some search) :: _ := broken.pending | none
    if chooser != payer || candidates != broken.zone arsenal || !search.clearArsenalOverflow ||
        (legalActions broken).contains ⟨.player payer, .pickShuffleCard none⟩ then none else
    runActions broken [⟨.player payer, .pickShuffleCard (some original)⟩, ⟨.player payer, .pickShuffleCard none⟩]
    else some broken
  let [triggered] ← some cleared.pendingTriggers | none
  let (cleaned, outcome) ← do
    let stacked ← runActions cleared [⟨.player opponent, .pickTriggerStart payer⟩,
      ⟨.player payer, .pickTrigger triggered.id⟩, ⟨.player opponent, .pass⟩]
    (step 64 stacked ⟨.player payer, .pass⟩).toOption
  return ready.hasArsenalSpace payer == faceUp && (legalActions placing).contains put == faceUp &&
    defended.arsenalCapacity payer == (if faceUp then 2 else 1) &&
    !expanded.hasArsenalSpace payer && noMore.pending == expanded.pending && reloadFrames.isEmpty &&
    (expanded.zone arsenal).length == (if faceUp then 2 else 1) &&
    moved && (broken.locate id).isNone && broken.zone arsenal == expanded.zone arsenal &&
    (cleared.zone arsenal).length == 1 &&
    outcome.countP (fun | .destroyed _ => true | _ => false) == 1 &&
    (cleaned.zone arsenal).isEmpty && cleaned.locate spare == some hand &&
    (cleaned.zone (.player payer .graveyard)).length == (if faceUp then 3 else 2)

#guard [true, false].all fun faceUp => horizonBreak faceUp == some true

-- A face-up arrow can be loaded into the extra space by a real bow.
-- If the equipment moves without being destroyed, the arsenal owner
-- chooses which card to clear and the other one stays.
private def horizonLeaves (clearFirst : Bool) : Option Bool := do
  let equipment := FabCards.ELE.ELE_213
  let bow := FabCards.ELE.ELE_033
  let firstCard := attack "Test arrow already in arsenal" 3 true
  let secondCard := attack "Test arrow loaded by Shiver" 2 true
  let arsenal := Zone.player payer .arsenal
  let (equipped, head) ← placeCard (board [equipment, bow, firstCard, secondCard]) payer .head equipment
  let (armed, source) ← placeCard equipped payer .weapon bow
  let (first, original) ← placeCard armed payer .arsenal firstCard
  let (ready, arrow) ← placeInHand first payer secondCard
  let (loaded, _) ← do
    let offered ← runActions ready (⟨.player payer, .activateAbility source 0 none⟩ :: passBoth)
    let chosen ← runActions offered [⟨.player payer, .pickShuffleCard (some arrow)⟩,
      ⟨.player payer, .pickShuffleCard none⟩]
    (step 64 chosen ⟨.player payer, .pickMode 0⟩).toOption
  let [second, previous] ← some (loaded.zone arsenal) | none
  let leave := Effect.prim (.moveCard (.declared head) .banished .top false)
  let (waiting, _) ← (advance 64 { loaded with pending := .run opponent head false [] [leave] :: loaded.pending } []).toOption
  let clearing := if clearFirst then original else second
  let surviving := if clearFirst then second else original
  let selected ← runActions waiting [⟨.player payer, .pickShuffleCard (some clearing)⟩]
  let (done, es) ← (step 64 selected ⟨.player payer, .pickShuffleCard none⟩).toOption
  return previous == original && (loaded.obj? second).any (!·.faceDown) &&
    waiting.arsenalCapacity payer == 1 && waiting.pendingTriggers.isEmpty &&
    done.zone arsenal == [surviving] && (done.zone (.player payer .graveyard)).length == 1 &&
    es.all (fun | .destroyed _ => false | _ => true)

#guard [true, false].all fun clearFirst => horizonLeaves clearFirst == some true

-- Exchanging the face-up card can remove the spare zone before the next
-- instruction tries to load the revealed deck card.
private def azaleaExchange (bottomFaceUp : Bool) : Option Bool := do
  let equipment := FabCards.ELE.ELE_213
  let hero := FabCards.ARC.ARC_038
  let up := attack "Test face-up card granting the spare arsenal zone" 3 true
  let down := attack "Test face-down card in the spare zone" 2 true
  let arrow := attack "Test top card to load with dominate" 4 true
  let arsenal := Zone.player payer .arsenal
  let deck := Zone.player payer .deck
  let (equipped, _) ← placeCard (board [equipment, hero, up, down, arrow]) payer .head equipment
  let (withHero, source) ← placeCard equipped payer .hero hero
  let (upArsenal, first) ← placeCard withHero payer .arsenal up
  let (full, second) ← placeCard upArsenal payer .arsenal down
  let hidden := updateSingleObject full second (fun obj => { obj with faceDown := true })
  let (ready, top) ← placeCard hidden payer .deck arrow
  let deciding ← runActions ready (⟨.player payer, .activateAbility source 0 none⟩ :: passBoth)
  let chosen := if bottomFaceUp then first else second
  let picking ← runActions deciding [⟨.player payer, .pickShuffleCard (some chosen)⟩]
  let (finished, es) ← (step 64 picking ⟨.player payer, .pickShuffleCard none⟩).toOption
  let loaded := es.findSome? fun
    | .moved old id origin destination =>
      if old == top && origin == deck && destination == arsenal then some id else none
    | _ => none
  let used := es.any fun
    | .moved old _ origin destination =>
      old == chosen && origin == arsenal && destination == deck
    | _ => false
  return used && (finished.poolOf payer).actionPoints == (ready.poolOf payer).actionPoints &&
    if bottomFaceUp then finished.zone arsenal == [second] && loaded.isNone && finished.locate top == some deck
    else (finished.zone arsenal).length == 2 && (finished.zone arsenal).contains first &&
      loaded.any (fun id => (finished.characteristics id).any (·.keywords.contains .dominate))

#guard [true, false].all fun bottomFaceUp => azaleaExchange bottomFaceUp == some true

end FabTest.EleClassRangerArsenalSimulations

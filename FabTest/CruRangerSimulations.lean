module

import FabTest.CruSimulationFixtures
meta import FabTest.CruSimulationFixtures

/-! # Crucible of War Ranger rule simulations -/

namespace FabTest.CruRangerSimulations

open Fab FabTest.CruSimulationFixtures

private def rangerBoard (cards : List CardDef) : GameState :=
  let initial : GameState :=
    { config := GameConfig.ccDuel, cards := ⟨cards⟩, turn := 3, active := some payer
      phase := .actionPhase, turnOrder := [payer, opponent], pending := [.priority payer 0] }
  ((initial.setLife payer 30).setLife opponent 30).setPool payer
    { actionPoints := 1, resources := 4 }

private def arrows : CardFilter := { subtypes := [.arrow] }

private def bowFixture (abilities : List Ability := []) : CardDef :=
  { id := ⟨"simulation-ranger-bow"⟩
    front := { name := "Test bow", types := [.weapon], subtypes := [.bow, .twoHanded], abilities } }

private def arrowFixture (name : String) (power : Int := 3) : CardDef :=
  { id := ⟨name⟩
    front := { name, types := [.action], subtypes := [.arrow, .attack], power := some power
               cost := some { actionPoints := 1 } } }

private def beginAttack (state : GameState) (id : ObjId) : Option GameState :=
  runActions state (⟨.player payer, .playCard id⟩ :: (passBoth ++ passBoth))

private def finishAttack (state : GameState) : Option GameState :=
  runActions state (⟨.player opponent, .defendDone⟩ :: (passBoth ++ passBoth ++ passBoth))

-- CRU121 loads only a selected arrow into an empty arsenal (CR 3.3.2, 5.2, 8.2.6).
private def loadArrowWithoutDrawing : Option Bool := do
  let bow := bowFixture [
    .activated .action true { actionPoints := 1 } [] none true
      { body := .prim (.putHandArsenal .controller arrows false) }]
  let arrow := arrowFixture "Test arrow for the bow"
  let plain : CardDef :=
    { id := ⟨"simulation-ranger-non-arrow"⟩, front := { name := "Test non-arrow", types := [.action] } }
  let (armed, bowId) ← placeCard (rangerBoard [bow, arrow, plain]) payer .weapon bow
  let (withDeck, top) ← placeCard armed payer .deck plain
  let (withPlain, plainId) ← placeInHand withDeck payer plain
  let (ready, arrowId) ← placeInHand withPlain payer arrow
  let activate : Action := ⟨.player payer, .activateAbility bowId 0 none⟩
  let choosing ← runActions ready (activate :: passBoth)
  let pick (id : Option ObjId) : Action := ⟨.player payer, .pickShuffleCard id⟩
  let loaded ← runActions choosing [pick (some arrowId), pick none]
  let declined ← runActions choosing [pick none]
  let (full, prior) ← placeCard ready payer .arsenal plain
  let unchanged ← runActions full (activate :: passBoth)
  let arsenal := Zone.player payer .arsenal
  let current ← (loaded.zone arsenal).head?
  let attack ← beginAttack loaded current
  return (legalActions choosing).contains (pick (some arrowId)) &&
    !(legalActions choosing).contains (pick (some plainId)) &&
    (loaded.zone (.player payer .deck)) == [top] && loaded.zone (.player payer .hand) == [plainId] &&
    (loaded.obj? current).any (fun obj => !obj.faceDown) &&
    loaded.poolOf payer == ready.poolOf payer && !(legalActions loaded).contains activate &&
    (declined.zone arsenal).isEmpty && (unchanged.zone arsenal) == [prior] &&
    (attack.combat.bind CombatChain.activeLink?).any (·.playedFromArsenal)

#guard loadArrowWithoutDrawing == some true

-- CRU122 checks that an arrow was face up just before it was played from
-- arsenal, and sacrifices equipment as a separate paid action (CR 3.3, 5.2, 8.3.3).
private def grantGoAgainIfFaceUp (state : GameState) (card : ObjId) (turn : Nat) :
    GameState :=
  if state.turn == turn && (state.zone (.player payer .arsenal)).contains card &&
      (state.obj? card).any (fun obj => !obj.faceDown) &&
      (state.objectFace? card).any (·.hasSubtype .arrow) then
    applyChainLinkMod state payer card [] (.nextCardPlayed arrows) (.grantKeyword .goAgain) .thisTurn
  else state

private def arsenalEquipmentScenario (faceUp fresh : Bool) : Option Bool := do
  let boots : CardDef :=
    { id := ⟨"simulation-face-up-arsenal-boots"⟩
      front := { name := "Test ranger equipment", types := [.equipment], subtypes := [.legs]
                 defense := some 2, keywords := [.bladeBreak]
                 abilities := [.activated .action false { actionPoints := 1, resources := 2 }
                   [{ cost := .destroySelf }] none true { body := .nop }] } }
  let bow := bowFixture []
  let arrow := arrowFixture "Test arsenal arrow"
  let (equipped, source) ← placeCard (rangerBoard [boots, bow, arrow]) payer .legs boots
  let (withBow, _) ← placeCard equipped payer .weapon bow
  let (ready, arrowId) ← placeCard withBow payer .arsenal arrow
  let faced := updateSingleObject ready arrowId (fun obj => { obj with faceDown := !faceUp })
  let (onChain, defended) ← moveObj faced source .combatChain .top false
  let broken := (applyEquipmentWear onChain defended).1
  let paid ← runActions faced [⟨.player payer, .activateAbility source 0 none⟩]
  let resolved ← runActions paid passBoth
  let turnBoard := { resolved with turn := if fresh then resolved.turn else resolved.turn + 1 }
  let prepared := grantGoAgainIfFaceUp turnBoard arrowId resolved.turn
  let attacked ← beginAttack prepared arrowId >>= finishAttack
  let link ← attacked.combat.bind CombatChain.activeLink?
  let destroyed (state : GameState) :=
    (state.zone (.player payer .graveyard)).any (fun id =>
      (state.cardDefOf? id).any (·.id == boots.id))
  return destroyed broken && destroyed paid && (paid.poolOf payer).actionPoints == 0 &&
    (resolved.poolOf payer).actionPoints == 1 && (resolved.poolOf payer).resources == 2 &&
    link.playedFromArsenal && linkHasKeyword attacked link .goAgain == (faceUp && fresh) &&
    (attacked.poolOf payer).actionPoints == (if faceUp && fresh then 1 else 0)

#guard arsenalEquipmentScenario true true == some true
#guard arsenalEquipmentScenario false true == some true
#guard arsenalEquipmentScenario true false == some true

end FabTest.CruRangerSimulations

module

import FabCards.DTD
import FabCards.HNT
import FabCards.OUT
import FabCards.PEN
import FabTest.CruSimulationFixtures
meta import FabCards.DTD
meta import FabCards.HNT
meta import FabCards.OUT
meta import FabCards.PEN
meta import FabTest.CruSimulationFixtures

namespace FabTest.LiveAttackConditionSimulations

open Fab FabCards FabTest.CruSimulationFixtures

private def bow := ARC.ARC_040
private def blocker := WTR.WTR_203_R
private def reaction := WTR.WTR_215_R

private def defenseEquipment : CardDef := {
  id := ⟨"fixture-defender-equipment"⟩
  front := { name := "Test equipment defender", types := [.equipment], subtypes := [.head], defense := some 1 } }

private def action (name : String) (body : Effect) : CardDef := {
  id := ⟨name⟩
  front := { name, types := [.instant], playEffect := some { body } } }

private def board (cards : List CardDef) : GameState :=
  let s : GameState := {
    config := .ccDuel, cards := ⟨[bow, blocker, reaction, defenseEquipment] ++ cards⟩, turn := 5,
    active := some payer, phase := .actionPhase, turnOrder := [payer, opponent],
    pending := [.priority payer 0] }
  ((s.setLife payer 30).setLife opponent 30).setPool payer { actionPoints := 3, resources := 12 }

private def act (kind : ActionKind) : Action := ⟨.player payer, kind⟩
private def other (kind : ActionKind) : Action := ⟨.player opponent, kind⟩

private def beginAttack (s : GameState) (id : ObjId) : Option GameState :=
  runActions s (act (.playCard id) :: passBoth ++ passBoth)

private def cut (card : CardDef) (condition : Nat) : Option Bool := do
  let ready := board [card]
  let past : ChainLink := {
    linkId := ⟨1⟩, attacker := payer, defender := opponent, hit := condition == 1,
    hitWeaponSubtypes := if condition == 1 then [.dagger] else [],
    flickedDaggerHits := if condition == 2 then [⟨99⟩] else [],
    attackLki := { cardId := none, name := "Earlier attack", owner := payer, controller := payer } }
  let ready := { ready with combat := some { step := .resolution, links := [past] } }
  let (ready, source) ← placeInHand ready payer card
  let fighting ← beginAttack ready source
  let active ← fighting.combat.bind CombatChain.activeLink?
  return linkAttackPower fighting active == (card.front.power.getD 0).toNat + (if condition == 0 then 0 else 1) &&
    linkHasKeyword fighting active .goAgain == (condition != 0)

#guard [HNT.HNT_176_R, HNT.HNT_177_Y, HNT.HNT_178_B].all
  fun card => [0, 1, 2].all fun condition => cut card condition == some true

private def widow (card : CardDef) : Option Bool := do
  let (s, _) ← placeCard (board [card]) payer .weapon bow
  let (s, id) ← placeCard s payer .arsenal card
  let (s, held) ← placeInHand s opponent blocker
  let (s, reactionId) ← placeInHand s opponent reaction
  let (s, equipment) ← placeCard s opponent .head defenseEquipment
  let fighting ← beginAttack s id
  let start ← fighting.combat.bind CombatChain.activeLink?
  let submitted ← runActions fighting [other (.defendCard held), other (.defendCard equipment)]
  let reacting ← runActions submitted (other .defendDone :: passBoth)
  let full ← reacting.combat.bind CombatChain.activeLink?
  let fired ← full.attack
  return linkAttackPower fighting start == (card.front.power.getD 0).toNat + 3 &&
    linkAttackPower reacting full == (card.front.power.getD 0).toNat &&
    (reacting.zone .combatChain).contains fired && !canPlayCard reacting opponent reactionId

#guard [OUT.OUT_133_R, OUT.OUT_134_Y, OUT.OUT_135_B].all fun card => widow card == some true

private def soul (card : CardDef) (cleaver : Bool) : Option Bool := do
  let (s, id) ← placeInHand (board [card]) payer card
  let (s, inSoul) ← placeCard s opponent .soul blocker
  let fighting ← beginAttack s id
  let active ← fighting.combat.bind CombatChain.activeLink?
  let (empty, _) ← moveObj fighting inSoul (.player opponent .graveyard) .top false
  let base := (card.front.power.getD 0).toNat
  return linkAttackPower fighting active == base + (if cleaver then 0 else 2) &&
    linkHasKeyword fighting active .goAgain == cleaver &&
    linkAttackPower empty active == base && !linkHasKeyword empty active .goAgain

#guard [DTD.DTD_181_R, DTD.DTD_182_Y, DTD.DTD_183_B].all fun card => soul card false == some true
#guard [DTD.DTD_184_R, DTD.DTD_185_Y, DTD.DTD_186_B].all fun card => soul card true == some true

private def bleeding (card : CardDef) (aimed : Bool) : Option Bool := do
  let (s, _) ← placeCard (board [card]) payer .weapon bow
  let (s, id) ← placeCard s payer .arsenal card
  let (s, exposed) ← placeCard s opponent .arsenal reaction
  let s := if aimed then updateSingleObject s id (·.addCounterVal .aim 1) else s
  let fighting ← beginAttack s id
  let hit ← runActions fighting (other .defendDone :: passBoth ++ passBoth)
  let done ← if aimed then resolveSingleTrigger hit else some hit
  return (done.locate exposed).isNone == aimed && hit.pendingTriggers.isEmpty == !aimed

#guard [DYN.DYN_162_R, DYN.DYN_163_Y, DYN.DYN_164_B].all
  fun card => [false, true].all fun aimed => bleeding card aimed == some true

private def insult (card : CardDef) (health : Int) : Option Bool := do
  let (s, id) ← placeInHand ((board [card]).setLife payer health) payer card
  let started ← runActions s (act (.playCard id) :: passBoth)
  let decided ← if health > 30 then resolveSingleTrigger started else some started
  let current ← decided.combat.bind CombatChain.activeLink?
  return started.pendingTriggers.isEmpty == (health ≤ 30) &&
    linkHasKeyword decided current .goAgain == (health > 30)

#guard [PEN.PEN_303_R, PEN.PEN_304_Y, PEN.PEN_305_B].all
  fun card => [29, 30, 31].all fun health => insult card health == some true

private def reorder (card : CardDef) (turnFaceUp : Bool) : Option Bool := do
  let play := if turnFaceUp then action "Test expose arsenal"
    (.prim (.chooseArsenalToTurnFaceUp .controller false))
    else action "Test load arsenal" (.prim (.putRequiredHandArsenal .controller { subtypes := [.arrow] }))
  let (s, bottom) ← placeCard (board [card, play]) payer .deck blocker
  let (s, second) ← placeCard s payer .deck blocker
  let (s, first) ← placeCard s payer .deck blocker
  let (s, arrow) ← placeCard s payer (if turnFaceUp then .arsenal else .hand) card
  let s := if turnFaceUp then updateSingleObject s arrow (fun o => { o with faceDown := true }) else s
  let (s, id) ← placeInHand s payer play
  let prepared ← runActions s (act (.playCard id) :: passBoth)
  let loaded ← if turnFaceUp then some prepared else
    match prepared.pending with
    | .chooseShuffleCards .. :: _ => runActions prepared [act (.pickShuffleCard (some arrow)), act (.pickShuffleCard none)]
    | _ => some prepared
  let choosing ← resolveSingleTrigger loaded
  let done ← runActions choosing [
    act (.pickShuffleCard (some second)), act (.pickShuffleCard (some first)), act (.pickShuffleCard none)]
  return done.zone (.player payer .deck) == [second, first, bottom] &&
    (done.zone (.player payer .arsenal)).any fun id => (done.obj? id).any (!·.faceDown)

#guard [OUT.OUT_130_R, OUT.OUT_131_Y, OUT.OUT_132_B].all
  fun card => [false, true].all fun turnFaceUp => reorder card turnFaceUp == some true

end FabTest.LiveAttackConditionSimulations

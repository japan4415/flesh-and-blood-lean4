module

import FabCards.EVO
import FabTest.CruSimulationFixtures
meta import FabCards.EVO
meta import FabTest.CruSimulationFixtures

namespace FabTest.EvoOffZoneSimulations

open Fab FabTest.CruSimulationFixtures
open FabCards.EVO

private def defenseCard (name : String) (type : CardType) : CardDef :=
  { id := ⟨name⟩, front := { name, types := [type], defense := some 1 } }

private def defender := defenseCard "Off-zone action" .action
private def equipment := defenseCard "Off-zone equipment" .equipment
private def reaction := defenseCard "Off-zone reaction" .defenseReaction
private def weapon := FabCards.TCC.TCC_002
private def silver := FabCards.EVR.EVR_195

private def expensive : CardDef :=
  { EVO_072_Y with
    id := ⟨"Off-zone expensive item"⟩
    front := { EVO_072_Y.front with cost := some { actionPoints := 1, resources := 2 } } }

private def board (cards : List CardDef) : GameState :=
  let s : GameState := {
    config := .ccDuel, cards := ⟨cards ++ [defender, equipment, reaction, expensive, weapon, silver]⟩,
    active := some payer, phase := .actionPhase, turn := 5, turnOrder := [payer, opponent],
    pending := [.priority payer 0] }
  ((s.setLife payer 30).setLife opponent 30).setPool payer { actionPoints := 5, resources := 12 }

private def play (card : ObjId) : Action := ⟨.player payer, .playCard card⟩
private def block (card : ObjId) : Action := ⟨.player opponent, .defendCard card⟩
private def done : Action := ⟨.player opponent, .defendDone⟩
private def mode (index : Nat) : Action := ⟨.player payer, .pickMode index⟩

private def ownedCards (s : GameState) (p : PlayerId) (z : ZoneKind) : List CardId :=
  (s.zone (.player p z)).filterMap fun id => (s.cardDefOf? id).map (·.id)

private def heist (take pay : Bool) : Option Bool := do
  let (s, cast) ← placeInHand (board [EVO_138_R, EVO_072_Y, EVO_095_B]) payer EVO_138_R
  let (s, _) ← placeCard s payer .deck defender
  let (s, eligible) ← placeCard s opponent .banished EVO_072_Y
  let (s, hidden) ← placeCard s opponent .banished EVO_072_Y
  let (s, other) ← placeCard s payer .banished EVO_095_B
  let (s, _) ← placeCard s opponent .banished expensive
  let s := updateSingleObject s hidden (fun object => { object with faceDown := true })
  let attacking ← runActions s (play cast :: ⟨.player payer, .pickMay false⟩ :: passBoth ++ passBoth)
  let damaged ← runActions attacking (done :: passBoth ++ passBoth)
  let choosing ← resolveSingleTrigger damaged
  let .chooseModal player _ _ _ choices _ :: _ := choosing.pending | none
  let selected ← choices.idxOf? (.prim (.putCrankPermanent eligible payer none))
  let declined ← runActions choosing [mode 0]
  let correctChoices := player == payer && choices.length == 3 &&
    choices.contains (.prim (.putCrankPermanent other payer none))
  if !take then return correctChoices && declined.locate eligible == some (.player opponent .banished)
  let offered ← runActions choosing [mode selected]
  let (entered, events) ← (step 64 offered (mode (if pay then 1 else 0))).toOption
  let [id] := entered.zone (.player payer .permanent) | none
  let object ← entered.obj? id
  let chars ← entered.characteristics id
  let destroyed := (destroyObject entered id).1
  return correctChoices && damaged.lifeOf opponent == 25 &&
    object.owner == opponent && chars.controller == payer && entered.locate eligible == none &&
    object.counterCount .steam == (if pay then 0 else 1) && events.contains (.cranked payer id) == pay &&
    ownedCards destroyed opponent .graveyard == [EVO_072_Y.id] &&
    (ownedCards entered opponent .banished).contains EVO_072_Y.id

#guard heist false false == some true
#guard [false, true].all fun pay => heist true pay == some true

private def grab (count : Nat) : Option Bool := do
  let (s, card) ← placeInHand (board [EVO_155_R, EVO_072_Y]) payer EVO_155_R
  let (s, item) ← placeCard s opponent .permanent EVO_072_Y
  let s := updateSingleObject { s with boostsThisTurn := List.replicate count payer } item
    (·.addCounterVal .steam 3)
  let attacking ← runActions s (play card :: passBoth ++ passBoth)
  let damaged ← runActions attacking (done :: passBoth ++ passBoth)
  let qualifies : Bool := count ≥ 2
  let settled ← if !qualifies then some damaged else do
    let choice ← resolveSingleTrigger damaged
    runActions choice [mode 0]
  let object ← settled.obj? item
  return damaged.pendingTriggers.length == (if qualifies then 1 else 0) &&
    damaged.lifeOf opponent == 30 - EVO_155_R.front.power.getD 0 - (if qualifies then 2 else 0) &&
    object.owner == opponent && object.controller == (if qualifies then payer else opponent) &&
    object.counterCount .steam == 3

#guard (List.range 4).all fun count => grab count == some true

private def alreadyDead (banishGear : Bool) : Option Bool := do
  let (s, card) ← placeInHand (board [EVO_236_R]) payer EVO_236_R
  let (s, _) ← placeCard s opponent .deck reaction
  let (s, action) ← placeInHand s opponent defender
  let (s, armor) ← placeCard s opponent .arms equipment
  let defending ← runActions s (play card :: passBoth ++ passBoth)
  let blocked ← runActions defending [block action, block armor]
  let link ← blocked.combat.bind CombatChain.activeLink?
  let normal ← link.defending.find? fun id => (blocked.cardDefOf? id).any (·.id == defender.id)
  let damaged ← runActions blocked (done :: passBoth ++ passBoth)
  let choosing ← resolveSingleTrigger damaged
  let .chooseModal _ _ _ _ choices _ :: _ := choosing.pending | none
  let selected := if banishGear then armor else normal
  let index ← choices.idxOf? (.prim (.banishTopAndLinkDefender (some opponent) (some link.linkId) (some selected)))
  let completed ← runActions choosing [mode index]
  let banished := ownedCards completed opponent .banished
  return choosing.zone (.player opponent .deck) == damaged.zone (.player opponent .deck) &&
    choices.length == 2 && banished.length == 2 && banished.contains reaction.id &&
    banished.contains (if banishGear then equipment.id else defender.id) &&
    completed.pendingTriggers.length == (if banishGear then 2 else 1)

#guard [false, true].all fun gear => alreadyDead gear == some true

private def emboldened (pickReaction : Bool) : Option Bool := do
  let (s, card) ← placeInHand (board [EVO_240_B]) payer EVO_240_B
  let (s, own) ← placeCard s payer .arsenal defender
  let (s, theirs) ← placeCard s opponent .arsenal reaction
  let (s, sword) ← placeCard s payer .weapon weapon
  let s := updateSingleObject (updateSingleObject s own (fun o => { o with faceDown := true }))
    theirs (fun o => { o with faceDown := true })
  let choosing ← runActions s (play card :: passBoth)
  let .chooseModal player _ _ _ choices _ :: _ := choosing.pending | none
  let target := if pickReaction then theirs else own
  let index ← choices.idxOf? (.prim (.exposeArsenalDefenseReaction (some target)))
  let (exposed, events) ← (step 64 choosing (mode index)).toOption
  let attack ← runActions exposed (⟨.player payer, .attackWeapon sword⟩ :: passBoth ++ passBoth)
  let link ← attack.combat.bind CombatChain.activeLink?
  return player == payer && choices.length == 2 &&
    events.contains (.madePublic (if pickReaction then opponent else payer) target
      (if pickReaction then reaction.id else defender.id)) &&
    (ownedCards exposed opponent .graveyard).contains reaction.id == pickReaction &&
    (exposed.obj? own).any (·.faceDown) == pickReaction &&
    linkAttackPower attack link == (if pickReaction then 3 else 2)

#guard [false, true].all fun reaction => emboldened reaction == some true

end FabTest.EvoOffZoneSimulations

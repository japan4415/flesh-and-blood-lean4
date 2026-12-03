module

import FabCards.DTD
import FabCards.EVO
import FabCards.HNT
import FabCards.OMN
import FabCards.OUT
import FabTest.CruSimulationFixtures
meta import FabCards.DTD
meta import FabCards.EVO
meta import FabCards.HNT
meta import FabCards.OMN
meta import FabCards.OUT
meta import FabTest.CruSimulationFixtures

namespace FabTest.GraveyardUpkeep

open Fab FabCards FabTest.CruSimulationFixtures

private def strike (name : String) (tags : List Supertype := []) : CardDef :=
  { id := ⟨name⟩
    front := {
      name, supertypes := tags, types := [.action], subtypes := [.attack], power := some 3,
      defense := some 3, cost := some { actionPoints := 1, resources := 2 } } }

private def sample : CardDef := strike "Fixture graveyard strike"

private def board (cards : List CardDef) : GameState :=
  let s : GameState :=
    { config := .ccDuel, cards := ⟨sample :: cards⟩, turn := 6, active := some payer,
      phase := .actionPhase, turnOrder := [payer, opponent], pending := [.priority payer 0] }
  ((s.setLife payer 30).setLife opponent 30).setPool payer { actionPoints := 5, resources := 10 }

private def act (kind : ActionKind) : Action := ⟨.player payer, kind⟩
private def opp (kind : ActionKind) : Action := ⟨.player opponent, kind⟩

private def cast (s : GameState) (card : CardDef) : Option GameState := do
  let (s, id) ← placeInHand s payer card
  runActions s (act (.playCard id) :: passBoth)

private def waitToReact (s : GameState) : Option GameState :=
  runActions s (passBoth ++ [opp .defendDone] ++ passBoth)

private def start (s : GameState) : Option GameState :=
  (advance 64 { s with pending := [.startPhaseWork payer, .actionPhaseStart payer] } []).toOption.map Prod.fst

private def chooseAllTriggers (s : GameState) : Option GameState := do
  runActions s (act (.pickTriggerStart payer) :: s.pendingTriggers.map (fun trigger => act (.pickTrigger trigger.id)))

private def namedPair (card : CardDef) (pay : Bool) : Option Bool := do
  let (s, _) ← placeCard (board [card]) payer .deck sample
  let (s, kept) ← placeCard s payer .graveyard sample
  let (s, first) ← placeCard s payer .graveyard card
  let (s, second) ← placeCard s payer .graveyard card
  let pending ← start s
  let offered ← chooseAllTriggers pending
  let result ← if pay then
      runActions offered [
        act (.pickMay true), act (.pickShuffleCard (some first)), act (.pickShuffleCard none),
        act (.pickShuffleCard (some second)), act (.pickShuffleCard none)]
    else runActions offered [act (.pickMay false), act (.pickMay false)]
  let isDracoFire := card.id == OMN.OMN_245_R.id
  return card.front.wfBool && (result.zone (.player payer .banished)).length == (if pay then 2 else 0) &&
    result.locate kept == some (.player payer .graveyard) &&
    (result.locate first).isNone == pay && (result.locate second).isNone == pay &&
    ((result.poolOf payer).resources == if pay && isDracoFire then 11 else 10) &&
    ((result.zone (.player payer .hand)).length == if pay && !isDracoFire then 1 else 0)

#guard [HNT.HNT_150_R, OMN.OMN_245_R].all fun card =>
  [false, true].all fun pay => namedPair card pay == some true

private def dracoAttack (ally : Bool) (draconic : Bool) : Option Bool := do
  let card := OMN.OMN_245_R
  let tags := if draconic then [.talent .draconic] else []
  let attacked := strike "Fixture Draco Fire attack" tags
  let attacker := if ally then
      { attacked with front := {
        attacked.front with
        subtypes := [.ally], life := some 5
        abilities := [.activated .action false { actionPoints := 1, resources := 2 } [] none false {
          body := .prim .allyAttack }] } }
    else attacked
  let s ← cast (board [card, attacker]) card
  let attacking ← if ally then do
      let (s, id) ← placeCard s payer .permanent attacker
      runActions s (act (.activateAbility id 0) :: passBoth)
    else cast s attacker
  let link ← attacking.combat.bind CombatChain.activeLink?
  return (attacking.poolOf payer).resources == (s.poolOf payer).resources - (if draconic then 1 else 2) &&
    linkAttackPower attacking link == (if draconic then 5 else 3)

#guard [true, false].all fun ally => [true, false].all fun draconic => dracoAttack ally draconic == some true

private def shadowpede : Option Bool := do
  let card := DTD.DTD_109_R
  let (s, inHand) ← placeInHand (board [card]) payer card
  let (s, buried) ← placeCard s payer .graveyard card
  let banished := Zone.player payer .banished
  let (s, inBanished) ← moveObj s inHand banished
  let (s, fromGraveyard) ← moveObj s buried banished
  let (removed, inGraveyard) ← moveObj s inBanished (.player payer .graveyard)
  let (returned, newlyBanished) ← moveObj removed inGraveyard banished
  let nextTurn := { s with turn := s.turn + 1 }
  let concealed := updateSingleObject s inBanished Object.conceal
  return card.front.wfBool && canPlayFromBanished s payer inBanished &&
    !canPlayFromBanished s payer fromGraveyard && !canPlayFromBanished returned payer newlyBanished &&
    !canPlayFromBanished nextTurn payer inBanished && !canPlayFromBanished concealed payer inBanished

#guard shadowpede == some true

private def hammer (usesWeapon : Bool) : Option Bool := do
  let card := DTD.DTD_105
  let (s, id) ← placeCard (board [card]) payer .weapon card
  let attacking ← if usesWeapon then runActions s (act (.attackWeapon id) :: passBoth) else cast s sample
  let source ← (attacking.combat.bind CombatChain.activeLink?).bind (·.attack)
  let reacting ← waitToReact attacking
  let hit ← runActions reacting (passBoth ++ passBoth)
  let (closed, _) ← (advance 64 { hit with pending := [.combatStep .close source] } []).toOption
  let settled ← if usesWeapon then resolveSingleTrigger closed else some closed
  return card.front.wfBool && ((settled.zone (.player payer .banished)).any (fun object =>
    (settled.cardDefOf? object).any (·.id == card.id))) == usesWeapon

#guard [false, true].all fun attacking => hammer attacking == some true

private def recovery (item : CardDef) (zone : ZoneKind) : Option Bool := do
  let silver := EVR.EVR_195
  let (s, buried) ← placeCard (board [item, silver]) payer .graveyard item
  let s := createTokens s payer silver.id 3
  let offered ← start s
  let ready ← chooseAllTriggers offered
  let equipped ← runActions ready [act (.pickMode 1)]
  return item.front.wfBool && equipped.locate buried == none &&
    (equipped.zone (.player payer zone)).length == 1 &&
    (equipped.zone (.player payer .permanent)).length == 1

#guard recovery OUT.OUT_011 .chest == some true
#guard recovery EVO.EVO_235 .arms == some true

private def shroud : Option Bool := do
  let gear := OUT.OUT_011
  let reaction : CardDef :=
    { id := ⟨"fixture-graveyard-reaction"⟩
      front := { name := "Fixture attack reaction", types := [.attackReaction], cost := some { resources := 1 } } }
  let (s, id) ← placeCard (board [gear, reaction]) payer .chest gear
  let (s, held) ← placeInHand s payer reaction
  let attacking ← cast s sample
  let ready ← waitToReact attacking
  let discounted ← runActions ready (act (.activateAbility id 1) :: passBoth)
  let paid ← runActions discounted [act (.playCard held)]
  return gear.front.wfBool && discounted.locate id == none &&
    (paid.poolOf payer).resources == (discounted.poolOf payer).resources

#guard shroud == some true

private def shriek (assassin : Bool) : Option Bool := do
  let gear := EVO.EVO_235
  let attacker := strike "Fixture Razor attack" (if assassin then [.class_ .assassin] else [])
  let (s, id) ← placeCard (board [gear, attacker]) payer .arms gear
  let (s, defender) ← placeInHand s opponent sample
  let attacking ← cast s attacker
  let guarding ← runActions attacking (passBoth ++ [opp (.defendCard defender)])
  let link ← guarding.combat.bind CombatChain.activeLink?
  let [blocking] := link.defending | none
  let ready ← runActions guarding ([opp .defendDone] ++ passBoth)
  let activate := act (.activateAbility id 1 (some blocking))
  let allowed := (legalActions ready).contains activate
  let reduced ← if allowed then runActions ready (activate :: passBoth) else some ready
  let link ← reduced.combat.bind CombatChain.activeLink?
  return allowed == assassin && linkTotalDefense reduced link == (if assassin then 2 else 3)

#guard [false, true].all fun assassin => shriek assassin == some true

end FabTest.GraveyardUpkeep

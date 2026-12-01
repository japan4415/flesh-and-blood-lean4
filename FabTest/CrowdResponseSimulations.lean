module

import FabCards.SUP
import FabTest.CruSimulationFixtures
meta import FabCards.SUP
meta import FabTest.CruSimulationFixtures

namespace FabTest.CrowdResponseSimulations

open Fab FabTest.CruSimulationFixtures

private def plain := FabCards.WTR.WTR_203_R

private def hero (name : String) (tags : List Supertype) : CardDef :=
  { id := ⟨name⟩, front := { name, types := [.hero], supertypes := tags, life := some 24, intellect := some 4 } }

private def hasResponse (s : GameState) (p : PlayerId) (response : CrowdResponse) : Bool :=
  s.crowdResponsesThisTurn.contains (p, response)

private def board (cards : List CardDef) (life : Int) : GameState :=
  let s : GameState :=
    { config := .ccDuel, cards := ⟨plain :: cards⟩, turn := 5, phase := .actionPhase,
      active := some payer, turnOrder := [payer, opponent], pending := [.priority payer 0] }
  ((s.setLife payer life).setLife opponent 24).setPool payer { actionPoints := 1, resources := 9 }

private def play (s : GameState) (card : CardDef) : Option GameState := do
  let (s, id) ← placeInHand s payer card
  runActions s (⟨.player payer, .playCard id⟩ :: passBoth)

private def resolveTrigger (s : GameState) : Option GameState := do
  let [trigger] := s.pendingTriggers | none
  runActions s ([⟨.player payer, .pickTriggerStart trigger.controller⟩,
    ⟨.player trigger.controller, .pickTrigger trigger.id⟩] ++ passBoth)

private def poses (first second : CardDef) (power : Int) : Option Bool := do
  let cheered ← play (board [first, second] 24) first
  let both ← play cheered second
  let attacking ← play both plain
  let link ← attacking.combat.bind CombatChain.activeLink?
  return hasResponse cheered payer .cheer && !hasResponse cheered payer .boo &&
    hasResponse both payer .cheer && hasResponse both payer .boo &&
    linkAttackPower attacking link == plain.front.power.getD 0 + power

#guard poses FabCards.SUP.SUP_057_R FabCards.SUP.SUP_120_R 7 == some true
#guard poses FabCards.SUP.SUP_058_Y FabCards.SUP.SUP_121_Y 5 == some true
#guard poses FabCards.SUP.SUP_059_B FabCards.SUP.SUP_122_B 3 == some true

private def fromLifeGap (card : CardDef) (life bonus : Int) (response : CrowdResponse) : Option Bool := do
  let attacking ← play (board [card] life) card
  let ready ← if bonus == 0 then some attacking else resolveTrigger attacking
  let link ← ready.combat.bind CombatChain.activeLink?
  return hasResponse ready payer response == (bonus > 0) &&
    linkAttackPower ready link == card.front.power.getD 0 + bonus

#guard [(FabCards.SUP.SUP_027_R, 1), (FabCards.SUP.SUP_028_Y, 1), (FabCards.SUP.SUP_029_B, 1)].all
  fun (card, boost) => fromLifeGap card 23 boost .cheer == some true && fromLifeGap card 24 0 .cheer == some true
#guard [(FabCards.SUP.SUP_090_R, 4), (FabCards.SUP.SUP_091_Y, 3), (FabCards.SUP.SUP_092_B, 2)].all
  fun (card, boost) => fromLifeGap card 25 boost .boo == some true && fromLifeGap card 24 0 .boo == some true

private def againstTalent (card : CardDef) (talent : Talent) (bonus : Int) (response : CrowdResponse) :
    Option Bool := do
  let role := hero "crowd-opponent" [.talent talent]
  let (s, _) ← placeCard (board [card, role] 24) opponent .hero role
  let declared ← play s card
  let attacking ← if bonus == 0 then some declared else resolveTrigger declared
  let link ← attacking.combat.bind CombatChain.activeLink?
  let defending ← runActions attacking passBoth
  let dealt ← runActions defending (⟨.player opponent, .defendDone⟩ :: (passBoth ++ passBoth))
  let decided ← if bonus == 0 then some dealt else resolveTrigger dealt
  return linkAttackPower attacking link == card.front.power.getD 0 + bonus &&
    !hasResponse attacking payer response && hasResponse decided payer response == (bonus > 0)

#guard [FabCards.SUP.SUP_049_R, FabCards.SUP.SUP_050_Y, FabCards.SUP.SUP_051_B].all fun card =>
  againstTalent card .reviled 1 .cheer == some true && againstTalent card .revered 0 .cheer == some true
#guard [FabCards.SUP.SUP_114_R, FabCards.SUP.SUP_115_Y, FabCards.SUP.SUP_116_B].all fun card =>
  againstTalent card .revered 3 .boo == some true && againstTalent card .reviled 0 .boo == some true

private def prime (card : CardDef) (expected : Int) : Option Bool := do
  let home := hero "crowd-home-role" [.talent .revered, .talent .reviled]
  let away := hero "crowd-away-role" [.talent .reviled]
  let (s, _) ← placeCard (board [card, home, away] 24) payer .hero home
  let (s, _) ← placeCard s opponent .hero away
  let standing ← play s card
  let attacked ← play standing plain
  let link ← attacked.combat.bind CombatChain.activeLink?
  return hasResponse standing payer .cheer && hasResponse standing payer .boo &&
    !hasResponse standing opponent .cheer && hasResponse standing opponent .boo &&
    linkAttackPower attacked link == plain.front.power.getD 0 + expected

#guard [(FabCards.SUP.SUP_236_R, 4), (FabCards.SUP.SUP_237_Y, 3), (FabCards.SUP.SUP_238_B, 2)].all
  fun (card, boost) => prime card boost == some true

end FabTest.CrowdResponseSimulations

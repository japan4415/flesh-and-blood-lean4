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

private def jaws (life : Int) (priorCheer : Bool) : Option Bool := do
  let card := FabCards.SUP.SUP_005_R
  let s := board [card] life
  let s := { s with crowdResponsesThisTurn := if priorCheer then [(payer, .cheer)] else [] }
  let attacked ← play s card
  let done ← if life < 24 then resolveTrigger attacked else some attacked
  let link ← done.combat.bind CombatChain.activeLink?
  return hasResponse done payer .cheer == (priorCheer || life < 24) &&
    linkHasKeyword done link .goAgain == (priorCheer || life < 24)

#guard [23, 24].all fun life => [false, true].all fun prior => jaws life prior == some true

private def lifeGear (card token : CardDef) (life : Int) (allowed : Bool) : Option Bool := do
  let (s, id) ← placeCard (board [card, token] life) payer .arms card
  let act : Action := ⟨.player payer, .activateAbility id 0⟩
  if !allowed then return !(legalActions s).contains act
  let done ← runActions s (act :: passBoth)
  return controlledPermanentCount done payer token.id == 3 && (done.locate id).isNone &&
    (done.poolOf payer).resources == 6 && (done.poolOf payer).actionPoints == 1

#guard [(FabCards.SUP.SUP_018, FabCards.SUP.SUP_241, 23), (FabCards.SUP.SUP_080, FabCards.TCC.TCC_105, 25)].all
  fun (card, token, life) => lifeGear card token life true == some true && lifeGear card token 24 false == some true

private def wild (cheered : Bool) : Option Bool := do
  let card := FabCards.SUP.SUP_019_Y
  let s := board [card] 24
  let s := { s with crowdResponsesThisTurn := if cheered then [(payer, .cheer)] else [(opponent, .cheer)] }
  let done ← play s card
  return (done.poolOf payer).resources == (if cheered then 9 else 6)

#guard [false, true].all fun cheered => wild cheered == some true

private def respondedBlock (card : CardDef) (response : CrowdResponse) (prior : Bool) : Option Bool := do
  let s := board [card] 24
  let s := { s with crowdResponsesThisTurn := if prior then [(opponent, response)] else [(payer, response)] }
  let (s, block) ← placeInHand s opponent card
  let attacking ← play s plain
  let declaring ← runActions attacking passBoth
  let done ← runActions declaring [⟨.player opponent, .defendCard block⟩, ⟨.player opponent, .defendDone⟩]
  let link ← done.combat.bind CombatChain.activeLink?
  let base := (card.front.defense.getD 0).toNat
  return objEffectiveDefense s block == card.front.defense && linkTotalDefense done link == base + if prior then 1 else 0

#guard [(FabCards.SUP.SUP_061_Y, .cheer), (FabCards.SUP.SUP_123_Y, .boo)].all fun (card, response) =>
  [false, true].all fun prior => respondedBlock card response prior == some true

private def tame (isReviled : Bool) : Option Bool := do
  let card := FabCards.SUP.SUP_024_R
  let role := hero "Fixture target hero" (if isReviled then [.talent .reviled] else [.talent .revered])
  let (s, _) ← placeCard (board [card, role] 24) opponent .hero role
  let (s, arsenal) ← placeCard s opponent .arsenal plain
  let attacking ← play s card
  let ready ← if isReviled then resolveTrigger attacking else some attacking
  let link ← ready.combat.bind CombatChain.activeLink?
  let defending ← runActions ready passBoth
  let hit ← runActions defending (⟨.player opponent, .defendDone⟩ :: passBoth ++ passBoth)
  let done ← if isReviled then resolveTrigger hit else some hit
  return linkAttackPower ready link == (card.front.power.getD 0).toNat + (if isReviled then 1 else 0) &&
    (done.locate arsenal).isNone == isReviled &&
    (done.zone (.player opponent .deck)).length == (if isReviled then 1 else 0)

#guard [false, true].all fun reviled => tame reviled == some true

private def pedestal : Option Bool := do
  let card := FabCards.SUP.SUP_014_B
  let tag (name : String) (supertypes : List Supertype) : CardDef :=
    { plain with id := ⟨name⟩, front := { plain.front with name, supertypes } }
  let revered := tag "Fixture Revered attack" [.talent .revered]
  let guardian := tag "Fixture Guardian attack" [.class_ .guardian]
  let (s, first) ← placeCard (board [card, revered, guardian] 24) payer .graveyard revered
  let (s, second) ← placeCard s payer .graveyard guardian
  let (s, bad) ← placeCard s payer .graveyard plain
  let entered ← play s card
  let choosing ← resolveTrigger entered
  let pick (id : Option ObjId) : Action := ⟨.player payer, .pickShuffleCard id⟩
  let options := legalActions choosing
  let done ← runActions choosing [pick (some first), pick none]
  let top ← (done.zone (.player payer .deck)).head?
  return options.contains (pick (some first)) && options.contains (pick (some second)) &&
    !(options.contains (pick (some bad))) && (done.cardDefOf? top).any (·.id == revered.id)

#guard pedestal == some true

end FabTest.CrowdResponseSimulations

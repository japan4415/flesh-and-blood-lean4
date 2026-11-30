module

import FabCards.EVR
import FabCards.ROS
import FabTest.CruSimulationFixtures
meta import FabCards.EVR
meta import FabCards.ROS
meta import FabTest.CruSimulationFixtures

namespace FabTest.AuraActivitySimulations

open Fab FabTest.CruSimulationFixtures

private def regular := FabCards.WTR.WTR_203_R
private def aura : CardDef :=
  { id := ⟨"aura-activity-test-action"⟩, front :=
    { name := "Fixture Aura", types := [.action], subtypes := [.aura], keywords := [.goAgain],
      cost := some { actionPoints := 1 } } }
private def auraToken : CardDef :=
  { id := ⟨"aura-activity-test-token"⟩, front :=
    { name := "Fixture Aura Token", types := [.token], subtypes := [.aura] } }
private def wrongToken := FabCards.DYN.DYN_243

private def board (cards : List CardDef) : GameState :=
  let s : GameState :=
    { config := .ccDuel, active := some payer, turn := 4, phase := .actionPhase,
      turnOrder := [payer, opponent], pending := [.priority payer 0],
      cards := ⟨[regular, aura, auraToken, wrongToken] ++ cards⟩ }
  ((s.setLife payer 22).setLife opponent 22).setPool payer { actionPoints := 1, resources := 8 }

private inductive AuraSetup where
  | none | played | ownCreation | giftToOpponent | opponentCreation | nonAuraCreation

private def play (id : ObjId) : Action := ⟨.player payer, .playCard id⟩

private def prepare (s : GameState) : AuraSetup → Option GameState
  | .none => some s
  | .played => do
    let (s, id) ← placeInHand s payer aura
    runActions s (play id :: passBoth)
  | mode =>
    let maker := match mode with | .opponentCreation => opponent | _ => payer
    let receiver := match mode with | .giftToOpponent => opponent | _ => maker
    let token := match mode with | .nonAuraCreation => wrongToken | _ => auraToken
    let frame := Frame.run maker ⟨0⟩ false [] [.prim (.createToken (.seated receiver) token.id 1)]
    ((advance 64 { s with pending := frame :: s.pending } []).toOption).map Prod.fst

private def fight (s : GameState) (card : CardDef) : Option GameState := do
  let (s, source) ← placeInHand s payer card
  runActions s (play source :: passBoth)

private def attackValue (card : CardDef) (setup : AuraSetup) (expectedPower : Int)
    (keyword : KeywordInst) (granted : Bool) : Option Bool := do
  let ready ← prepare (board [card]) setup
  let attacking ← fight ready card
  let link ← attacking.combat.bind CombatChain.activeLink?
  return linkAttackPower attacking link == expectedPower.toNat && linkHasKeyword attacking link keyword == granted

#guard [FabCards.EVR.EVR_110_R, FabCards.EVR.EVR_111_Y, FabCards.EVR.EVR_112_B].all fun card =>
  let power := card.front.power.getD 0
  attackValue card .played power .dominate true == some true &&
  attackValue card .giftToOpponent power .dominate true == some true &&
  attackValue card .opponentCreation power .dominate false == some true

#guard [FabCards.EVR.EVR_116_R, FabCards.EVR.EVR_117_Y, FabCards.EVR.EVR_118_B].all fun card =>
  let power := card.front.power.getD 0
  attackValue card .ownCreation (power + 3) .dominate false == some true &&
  attackValue card .nonAuraCreation power .dominate false == some true

#guard [FabCards.ROS.ROS_124_R, FabCards.ROS.ROS_125_Y, FabCards.ROS.ROS_126_B].all fun card =>
  let power := card.front.power.getD 0
  attackValue card .played power .overpower true == some true &&
  attackValue card .none power .overpower false == some true

#guard [FabCards.ROS.ROS_140_R, FabCards.ROS.ROS_141_Y, FabCards.ROS.ROS_142_B].all fun card =>
  let power := card.front.power.getD 0
  attackValue card .played (power + 2) .dominate false == some true &&
  attackValue card .none power .dominate false == some true

#guard [FabCards.ROS.ROS_149_R, FabCards.ROS.ROS_150_Y, FabCards.ROS.ROS_151_B].all fun card =>
  let power := card.front.power.getD 0
  attackValue card .played power .goAgain true == some true &&
  attackValue card .none power .goAgain false == some true

private def finishHit (attacking : GameState) : Option GameState := do
  let defending ← runActions attacking passBoth
  runActions defending (⟨.player opponent, .defendDone⟩ :: (passBoth ++ passBoth))

private def resolveHit (s : GameState) : Option GameState := do
  let [trigger] := s.pendingTriggers | none
  runActions s ([⟨.player payer, .pickTriggerStart payer⟩, ⟨.player payer, .pickTrigger trigger.id⟩] ++ passBoth)

private def recovery (take : Bool) : Option Bool := do
  let card := FabCards.EVR.EVR_110_R
  let (s, nonattack) ← placeCard (board [card]) payer .graveyard aura
  let (s, invalid) ← placeCard s payer .graveyard regular
  let (s, top) ← placeCard s payer .deck regular
  let attack ← fight s card
  let hit ← finishHit attack
  let choice ← resolveHit hit
  let pick (id : Option ObjId) := Action.mk (.player payer) (.pickShuffleCard id)
  let selecting ← if take then runActions choice [pick (some nonattack)] else some choice
  let moved ← runActions selecting [pick none]
  let deck := moved.zone (.player payer .deck)
  return (legalActions choice).contains (pick (some nonattack)) &&
    !(legalActions choice).contains (pick (some invalid)) && deck.head? == some top &&
    (if take then deck.length == 2 && (deck.getLast?.bind moved.cardDefOf?).any (·.id == aura.id)
     else deck == [top] && moved.locate nonattack == some (.player payer .graveyard))

#guard recovery true == some true
#guard recovery false == some true

private def forcedDiscard (card : CardDef) (created : Bool) : Option Bool := do
  let (s, held) ← placeInHand (board [card]) opponent regular
  let ready ← prepare s (if created then .ownCreation else .none)
  let attack ← fight ready card
  let hit ← finishHit attack
  if created then
    let done ← resolveHit hit
    return (done.zone (.player opponent .hand)).isEmpty
  else return hit.pendingTriggers.isEmpty && (hit.zone (.player opponent .hand)).contains held

#guard [FabCards.EVR.EVR_113_R, FabCards.EVR.EVR_114_Y, FabCards.EVR.EVR_115_B].all fun card =>
  forcedDiscard card true == some true && forcedDiscard card false == some true

private def weaponPower (auraPlayed : Bool) : Option Nat := do
  let card := FabCards.ROS.ROS_003
  let ready ← prepare (board [card]) (if auraPlayed then .played else .none)
  let (s, source) ← placeCard ready payer .weapon card
  let attack ← runActions s (⟨.player payer, .attackWeapon source⟩ :: passBoth)
  let link ← attack.combat.bind CombatChain.activeLink?
  return linkAttackPower attack link

#guard weaponPower true == some ((FabCards.ROS.ROS_003.front.power.getD 0).toNat + 2)
#guard weaponPower false == some (FabCards.ROS.ROS_003.front.power.getD 0).toNat

end FabTest.AuraActivitySimulations

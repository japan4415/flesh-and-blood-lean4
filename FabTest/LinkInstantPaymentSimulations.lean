module

import FabCards.OMN
import FabCards.PEN
import FabCards.ROS
import FabTest.CruSimulationFixtures
meta import FabCards.OMN
meta import FabCards.PEN
meta import FabCards.ROS
meta import FabTest.CruSimulationFixtures

namespace FabTest.LinkInstantPaymentSimulations

open Fab FabTest.CruSimulationFixtures

private def instant : CardDef :=
  { id := ⟨"link-instant-card"⟩, front := { name := "Instant fixture", types := [.instant] } }

private def equipment : CardDef :=
  { id := ⟨"link-instant-activation"⟩
    front :=
      { name := "Equipment fixture", types := [.equipment], subtypes := [.head],
        abilities := [.activated .instant false {} [] none false { body := .nop }] } }

private def ordinary := FabCards.WTR.WTR_203_R
private def flow := FabCards.OMN.OMN_203

private def board (card : CardDef) : GameState :=
  let s : GameState :=
    { config := .ccDuel, cards := ⟨[card, instant, equipment, ordinary, flow]⟩
      active := some payer, turn := 4, turnOrder := [payer, opponent], phase := .actionPhase,
      pending := [.priority payer 0] }
  ((s.setLife payer 24).setLife opponent 24).setPool payer { resources := 10, actionPoints := 1 }

private def play (p : PlayerId) (id : ObjId) : Action := ⟨.player p, .playCard id⟩

private inductive Payment where
  | none | beforeLink | onLink | defenseCard | ability
  deriving BEq

private def attacking (card : CardDef) (source : Payment) (bonus : Nat) (extraKeyword : Bool) :
    Option Bool := do
  let (s, id) ← placeInHand (board card) payer card
  let (s, own) ← placeInHand s payer instant
  let (s, other) ← placeInHand s opponent instant
  let (s, gear) ← placeCard s payer .head equipment
  let played ← runActions s [play payer id]
  let staged ← if source == .beforeLink then runActions played (play payer own :: passBoth) else some played
  let linkStarts ← runActions staged passBoth
  let after ← match source with
    | .onLink => runActions linkStarts [play payer own]
    | .defenseCard => runActions linkStarts [⟨.player payer, .pass⟩, play opponent other]
    | .ability => runActions linkStarts [⟨.player payer, .activateAbility gear 0⟩]
    | _ => some linkStarts
  let link ← after.combat.bind CombatChain.activeLink?
  let active := source == .onLink
  let recorded := if active then [payer] else if source == .defenseCard then [opponent] else []
  return link.instantCardPlayers == recorded &&
    linkAttackPower after link == (card.front.power.getD 0).toNat + (if active then bonus else 0) &&
    linkHasKeyword after link .goAgain == (card.front.keywords.contains .goAgain || (active && extraKeyword))

private def cases (card : CardDef) (bonus : Nat) (extraKeyword : Bool := false) : Bool :=
  ([.none, .beforeLink, .onLink, .defenseCard, .ability] : List Payment).all
    fun source => attacking card source bonus extraKeyword == some true

#guard [FabCards.ROS.ROS_089_R, FabCards.ROS.ROS_090_Y, FabCards.ROS.ROS_091_B].all
  fun card => cases card 0 true

#guard [(FabCards.PEN.PEN_243_R, 3), (FabCards.PEN.PEN_244_Y, 2), (FabCards.PEN.PEN_245_B, 1)].all
  fun (card, power) => cases card power

#guard [(FabCards.OMN.OMN_166_R, 2), (FabCards.OMN.OMN_167_Y, 2), (FabCards.OMN.OMN_168_B, 2),
  (FabCards.OMN.OMN_178_R, 3), (FabCards.OMN.OMN_179_Y, 2), (FabCards.OMN.OMN_180_B, 1)].all
    fun (card, power) => cases card power

private def flowHit (card : CardDef) (boost : Bool) : Option Bool := do
  let (s, id) ← placeInHand (board card) payer card
  let (s, spell) ← placeInHand s payer instant
  let attacking ← runActions s (play payer id :: passBoth)
  let powered ← if boost then runActions attacking (play payer spell :: passBoth) else some attacking
  let started ← runActions powered passBoth
  let damaged ← runActions started (⟨.player opponent, .defendDone⟩ :: (passBoth ++ passBoth))
  let hits := (card.front.power.getD 0) > 0
  if boost || hits then
    let [trigger] := damaged.pendingTriggers | none
    let givesFlow ← runActions damaged ([⟨.player payer, .pickTriggerStart payer⟩,
      ⟨.player payer, .pickTrigger trigger.id⟩] ++ passBoth)
    return controlledPermanentCount givesFlow payer flow.id == 1 &&
      controlledPermanentCount givesFlow opponent flow.id == 0
  else return damaged.pendingTriggers.isEmpty && damaged.lifeOf opponent == 24

#guard [FabCards.OMN.OMN_166_R, FabCards.OMN.OMN_167_Y, FabCards.OMN.OMN_168_B,
  FabCards.OMN.OMN_178_R, FabCards.OMN.OMN_179_Y, FabCards.OMN.OMN_180_B].all fun card =>
    flowHit card false == some true && flowHit card true == some true

private def guarding (card : CardDef) (otherHero : Bool) : Option Bool := do
  let (s, id) ← placeInHand (board card) payer ordinary
  let (s, blocker) ← placeInHand s opponent card
  let (s, spell) ← placeInHand s (if otherHero then payer else opponent) instant
  let started ← runActions s (play payer id :: (passBoth ++ passBoth))
  let guarded ← runActions started (⟨.player opponent, .defendDone⟩ :: passBoth)
  let reacting ← runActions guarded ([⟨.player payer, .pass⟩, play opponent blocker] ++ passBoth.reverse)
  let after ← if otherHero then runActions reacting [play payer spell] else
    runActions reacting [⟨.player payer, .pass⟩, play opponent spell]
  let link ← after.combat.bind CombatChain.activeLink?
  let [live] := link.defending | none
  return objEffectiveDefense reacting live == card.front.defense &&
    objEffectiveDefense after live == card.front.defense.map (· + if otherHero then 0 else 1)

#guard [FabCards.OMN.OMN_181_R, FabCards.OMN.OMN_182_Y, FabCards.OMN.OMN_183_B].all fun card =>
  guarding card true == some true && guarding card false == some true

end FabTest.LinkInstantPaymentSimulations

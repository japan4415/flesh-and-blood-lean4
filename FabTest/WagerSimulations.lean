module

import FabCards.HVY
import FabCards.MPW
import FabTest.CruSimulationFixtures
meta import FabCards.HVY
meta import FabCards.MPW
meta import FabTest.CruSimulationFixtures

namespace FabTest.WagerSimulations

open Fab FabTest.CruSimulationFixtures

private def sword := FabCards.WTR.WTR_115

private def block : CardDef :=
  { id := ⟨"wager-test-block"⟩
    front := { name := "Test block", types := [.action], defense := some 25 } }

private def board (cards : List CardDef) : GameState :=
  let initial : GameState :=
    { config := .ccDuel, cards := ⟨block :: sword :: cards⟩, active := some payer, turn := 4
      turnOrder := [payer, opponent], phase := .actionPhase, pending := [.priority payer 0] }
  ((initial.setLife payer 30).setLife opponent 30).setPool payer { resources := 14, actionPoints := 3 }

private def chooseTriggers (s : GameState) : Option GameState :=
  runActions s ([⟨.player payer, .pickTriggerStart payer⟩] ++
    s.pendingTriggers.map (fun trigger => ⟨.player payer, .pickTrigger trigger.id⟩))

private def resolveOne (s : GameState) : Option GameState := do
  let [_] ← some s.pendingTriggers | none
  let stacked ← chooseTriggers s
  runActions stacked passBoth

private def install (s : GameState) (card : CardDef) : Option GameState := do
  let (ready, id) ← placeInHand s payer card
  runActions ready (⟨.player payer, .playCard id⟩ :: passBoth)

private def damage (s : GameState) (hit : Bool) : Option GameState := do
  let (ready, defendedWith) ← placeInHand s opponent block
  let defended ← if hit then some ready else runActions ready [⟨.player opponent, .defendCard defendedWith⟩]
  runActions defended (⟨.player opponent, .defendDone⟩ :: (passBoth ++ passBoth))

private def directWager (attack : CardDef) (prizes : List CardDef) (accept hit : Bool) : Option Bool := do
  let (ready, id) ← placeInHand (board (attack :: prizes)) payer attack
  let waiting ← runActions ready (⟨.player payer, .playCard id⟩ :: passBoth)
  let offered ← resolveOne waiting
  let started ← runActions offered [⟨.player payer, .pickMay accept⟩]
  let link ← started.combat.bind CombatChain.activeLink?
  let entered ← runActions started passBoth
  let damaged ← damage entered hit
  let winner := if hit then payer else opponent
  let loser := if hit then opponent else payer
  if !accept then
    return link.pendingWagers.isEmpty && damaged.pendingTriggers.isEmpty &&
      (damaged.zone (.player winner .permanent)).isEmpty
  let awarded ← resolveOne damaged
  return link.pendingWagers.length == 1 &&
    prizes.all (fun reward => controlledPermanentCount awarded winner reward.id == 1) &&
    (awarded.zone (.player loser .permanent)).isEmpty

#guard [FabCards.HVY.HVY_149_R, FabCards.HVY.HVY_150_Y, FabCards.HVY.HVY_151_B].all fun card =>
  directWager card [FabCards.TCC.TCC_105] true true == some true &&
    directWager card [FabCards.TCC.TCC_105] true false == some true

#guard [FabCards.HVY.HVY_169_R, FabCards.HVY.HVY_170_Y, FabCards.HVY.HVY_171_B].all fun card =>
  directWager card [FabCards.HVY.HVY_240] true false == some true

#guard [FabCards.HVY.HVY_189_R, FabCards.HVY.HVY_190_Y, FabCards.HVY.HVY_191_B].all fun card =>
  directWager card [FabCards.TCC.TCC_107] false true == some true &&
    directWager card [FabCards.TCC.TCC_107] true true == some true

#guard directWager FabCards.HVY.HVY_057_R
  [FabCards.DYN.DYN_243, FabCards.TCC.TCC_105, FabCards.TCC.TCC_107] true false == some true

private def weaponAttackDefending (s : GameState) (weapon : ObjId) (hasTrigger : Bool) :
    Option GameState := do
  let waiting ← runActions s (⟨.player payer, .attackWeapon weapon⟩ :: passBoth)
  let registered ← if hasTrigger then resolveOne waiting else pure waiting
  runActions registered passBoth

private def actionWager (card prize : CardDef) (bonus : Int) (optional : Bool) : Option Bool := do
  let (ready, weapon) ← placeCard (board [card, prize]) payer .weapon sword
  let enhanced ← install ready card
  let waiting ← runActions enhanced (⟨.player payer, .attackWeapon weapon⟩ :: passBoth)
  let resolved ← resolveOne waiting
  let started ← if optional then runActions resolved [⟨.player payer, .pickMay true⟩] else pure resolved
  let link ← started.combat.bind CombatChain.activeLink?
  let entered ← runActions started passBoth
  let dealt ← damage entered true
  let awarded ← resolveOne dealt
  return linkAttackPower started link == 3 + bonus && controlledPermanentCount awarded payer prize.id == 1

#guard [ (FabCards.HVY.HVY_124_R, 3), (FabCards.HVY.HVY_125_Y, 2), (FabCards.HVY.HVY_126_B, 1) ].all
  fun (card, bonus) => actionWager card FabCards.HVY.HVY_240 bonus true == some true

#guard [ (FabCards.HVY.HVY_130_R, 3), (FabCards.HVY.HVY_131_Y, 2), (FabCards.HVY.HVY_132_B, 1) ].all
  fun (card, bonus) => actionWager card FabCards.TCC.TCC_107 bonus true == some true

#guard [ (FabCards.HVY.HVY_235_R, 3), (FabCards.HVY.HVY_236_Y, 2), (FabCards.HVY.HVY_237_B, 1) ].all
  fun (card, bonus) => actionWager card FabCards.DYN.DYN_243 bonus true == some true

#guard [ (FabCards.MPW.MPW_109_R, 3), (FabCards.MPW.MPW_110_Y, 2), (FabCards.MPW.MPW_111_B, 1) ].all
  fun (card, bonus) => actionWager card FabCards.MPW.MPW_134 bonus false == some true

#guard [ (FabCards.MPW.MPW_126_R, 3), (FabCards.MPW.MPW_127_Y, 2), (FabCards.MPW.MPW_128_B, 1) ].all
  fun (card, bonus) => actionWager card FabCards.MPW.MPW_135 bonus false == some true

private def drawWager (card : CardDef) (bonus : Int) (hit : Bool) : Option Bool := do
  let winner := if hit then payer else opponent
  let (armed, weapon) ← placeCard (board [card]) payer .weapon sword
  let (loaded, _) ← placeCard armed winner .deck block
  let enhanced ← install loaded card
  let entered ← weaponAttackDefending enhanced weapon true
  let link ← entered.combat.bind CombatChain.activeLink?
  let dealt ← damage entered hit
  let awarded ← resolveOne dealt
  return linkAttackPower entered link == 3 + bonus && (awarded.zone (.player winner .deck)).isEmpty &&
    (awarded.zone (.player winner .hand)).length == 1

#guard [ (FabCards.MPW.MPW_060_R, 5), (FabCards.MPW.MPW_061_Y, 4), (FabCards.MPW.MPW_062_B, 3) ].all
  fun (card, bonus) => [true, false].all (drawWager card bonus · == some true)

private def reactionWager (card : CardDef) (bonus : Int) (prize : Option CardDef) (hit : Bool) : Option Bool := do
  let (armed, weapon) ← placeCard (board (card :: prize.toList)) payer .weapon sword
  let (ready, source) ← placeInHand armed payer card
  let defending ← weaponAttackDefending ready weapon false
  let (blocked, defender) ← placeInHand defending opponent block
  let decided ← if hit then pure blocked else runActions blocked [⟨.player opponent, .defendCard defender⟩]
  let reacting ← runActions decided [⟨.player opponent, .defendDone⟩]
  let reactionStep ← runActions reacting passBoth
  let wagered ← runActions reactionStep (⟨.player payer, .playCard source⟩ :: passBoth)
  let link ← wagered.combat.bind CombatChain.activeLink?
  let dealt ← runActions wagered passBoth
  let awarded ← resolveOne dealt
  let winner := if hit then payer else opponent
  return linkAttackPower wagered link == 3 + bonus &&
    match prize with
    | none => awarded.lifeOf winner == dealt.lifeOf winner - 1
    | some token => controlledPermanentCount awarded winner token.id == 1

#guard [ (FabCards.MPW.MPW_076_R, 4), (FabCards.MPW.MPW_077_Y, 3), (FabCards.MPW.MPW_078_B, 2) ].all
  fun (card, bonus) => [true, false].all (reactionWager card bonus (some FabCards.MPW.MPW_135) · == some true)

#guard [ (FabCards.MPW.MPW_090_R, 4), (FabCards.MPW.MPW_091_Y, 3), (FabCards.MPW.MPW_092_B, 2) ].all
  fun (card, bonus) => [true, false].all (reactionWager card bonus (some FabCards.MPW.MPW_134) · == some true)

#guard [true, false].all (reactionWager FabCards.MPW.MPW_043_R 1 none · == some true)

private def guardianWager (aura reward : CardDef) (bonus : Int) : Option Bool := do
  let hammer := FabCards.WTR.WTR_040
  let (armed, weapon) ← placeCard (board [aura, reward, hammer]) payer .weapon hammer
  let installed ← install armed aura
  let start := { installed with turn := 6, pending := [.startPhaseWork payer, .actionPhaseStart payer] }
  let (triggered, _) ← (advance 64 start []).toOption
  let active ← chooseTriggers triggered
  let waiting ← runActions active (⟨.player payer, .attackWeapon weapon⟩ :: passBoth)
  let resolved ← resolveOne waiting
  let started ← runActions resolved [⟨.player payer, .pickMay true⟩]
  let link ← started.combat.bind CombatChain.activeLink?
  let entered ← runActions started passBoth
  let dealt ← damage entered true
  let awarded ← resolveOne dealt
  return linkAttackPower started link == 4 + bonus && controlledPermanentCount awarded payer reward.id == 1

#guard [ (FabCards.HVY.HVY_083_R, 5), (FabCards.HVY.HVY_084_Y, 4), (FabCards.HVY.HVY_085_B, 3) ].all
  fun (card, bonus) => guardianWager card FabCards.TCC.TCC_107 bonus == some true

#guard [ (FabCards.HVY.HVY_086_R, 5), (FabCards.HVY.HVY_087_Y, 4), (FabCards.HVY.HVY_088_B, 3) ].all
  fun (card, bonus) => guardianWager card FabCards.TCC.TCC_105 bonus == some true

private def wagerDiscards (hit : Bool) : Option Bool := do
  let card := FabCards.MPW.MPW_044_Y
  let winner := if hit then payer else opponent
  let (armed, weapon) ← placeCard (board [card]) payer .weapon sword
  let (first, kept) ← placeInHand armed winner block
  let (second, selected) ← placeInHand first winner block
  let (ready, source) ← placeInHand second payer card
  let defending ← weaponAttackDefending ready weapon false
  let guarded ← if hit then pure defending else do
    let (withBlock, defender) ← placeInHand defending opponent block
    runActions withBlock [⟨.player opponent, .defendCard defender⟩]
  let reacting ← runActions guarded (⟨.player opponent, .defendDone⟩ :: passBoth)
  let reacting ← runActions reacting (⟨.player payer, .playCard source⟩ :: passBoth)
  let dealt ← runActions reacting passBoth
  let prompted ← resolveOne dealt
  let (discarded, events) ← (step 64 prompted ⟨.player winner, .pickDiscardCard selected⟩).toOption
  return discarded.zone (.player winner .hand) == [kept] && events.any fun
    | .discarded player _ => player == winner
    | _ => false

#guard wagerDiscards true == some true
#guard wagerDiscards false == some true

private def twoWagers (preventDamage : Bool) : Option Bool := do
  let setup := FabCards.MPW.MPW_109_R
  let reaction := FabCards.MPW.MPW_076_R
  let dance := FabCards.MPW.MPW_134
  let flurry := FabCards.MPW.MPW_135
  let (armed, weapon) ← placeCard (board [setup, reaction, dance, flurry]) payer .weapon sword
  let enhanced ← install armed setup
  let (ready, source) ← placeInHand enhanced payer reaction
  let defending ← weaponAttackDefending ready weapon true
  let reacting ← runActions defending (⟨.player opponent, .defendDone⟩ :: passBoth)
  let announced ← runActions reacting (⟨.player payer, .playCard source⟩ :: passBoth)
  let attack ← announced.combat.bind CombatChain.activeLink?
  let guarded := if preventDamage then
    (execPrim announced opponent weapon [] (.preventDamageOnce .controller (.const 25))).1 else announced
  let dealt ← runActions guarded passBoth
  let stacked ← chooseTriggers dealt
  let rewarded ← runActions stacked (passBoth ++ passBoth)
  let winner := if preventDamage then opponent else payer
  return attack.pendingWagers.length == 2 && dealt.pendingTriggers.length == 2 &&
    controlledPermanentCount rewarded winner dance.id == 1 &&
    controlledPermanentCount rewarded winner flurry.id == 1

#guard twoWagers false == some true
#guard twoWagers true == some true

private def closedBeforeDamage : Option Bool := do
  let base := FabCards.HVY.HVY_149_R
  let phantasm := { base with front := { base.front with keywords := [.phantasm] } }
  let defender : CardDef :=
    { block with id := ⟨"wager-phantasm-defender"⟩
                 front := { block.front with subtypes := [.attack], power := some 6 } }
  let reward := FabCards.TCC.TCC_105
  let (withDefender, blockId) ← placeInHand (board [phantasm, defender, reward]) opponent defender
  let (ready, id) ← placeInHand withDefender payer phantasm
  let waiting ← runActions ready (⟨.player payer, .playCard id⟩ :: passBoth)
  let offered ← resolveOne waiting
  let wagered ← runActions offered (⟨.player payer, .pickMay true⟩ :: passBoth)
  let closed ← runActions wagered
    ([⟨.player opponent, .defendCard blockId⟩, ⟨.player opponent, .defendDone⟩] ++ passBoth)
  return closed.combat.isNone && closed.pendingTriggers.isEmpty &&
    controlledPermanentCount closed payer reward.id == 0 && controlledPermanentCount closed opponent reward.id == 0

#guard closedBeforeDamage == some true

end FabTest.WagerSimulations

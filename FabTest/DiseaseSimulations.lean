module

import FabCards.CRU
import FabCards.ELE
import FabCards.MPA
import FabCards.MPW
import FabCards.OUT
import FabCards.UPR
import FabTest.CruSimulationFixtures
import Fab.Invariant.Info
meta import FabCards.CRU
meta import FabCards.ELE
meta import FabCards.MPA
meta import FabCards.MPW
meta import FabCards.OUT
meta import FabCards.UPR
meta import FabTest.CruSimulationFixtures
meta import Fab.Invariant.Info

namespace FabTest.DiseaseSimulations

open Fab FabTest.CruSimulationFixtures

private def sandbox (cards : List CardDef) : GameState :=
  let start : GameState :=
    { config := .ccDuel, cards := ⟨cards⟩, active := some payer, turn := 4
      turnOrder := [payer, opponent], phase := .actionPhase
      pending := [.priority payer 0, .endPhaseStart payer] }
  (start.setLife payer 20).setLife opponent 20

private def enterEndPhase (s : GameState) : Option GameState :=
  runActions s passBoth

private def orderEndTrigger (s : GameState) : Option GameState := do
  let started ← enterEndPhase s
  let [trigger] ← some started.pendingTriggers | none
  runActions started [⟨.player payer, .pickTriggerStart payer⟩,
    ⟨.player payer, .pickTrigger trigger.id⟩]

private def fixture (name : String) : CardDef :=
  { id := ⟨name⟩, front := { name, types := [.action], pitch := some 3 } }

private def inertiaOrder : Option Bool := do
  let disease := FabCards.OUT.OUT_236
  let upper := fixture "deck-top"
  let arsenal := fixture "arsenal"
  let first := fixture "first-hand"
  let second := fixture "second-hand"
  let (withDisease, token) ← placeCard (sandbox [disease, upper, arsenal, first, second]) payer .permanent disease
  let (withDeck, top) ← placeCard withDisease payer .deck upper
  let (withArsenal, hidden) ← placeCard withDeck payer .arsenal arsenal
  let setFaceDown := updateSingleObject withArsenal hidden (fun obj => { obj with faceDown := true })
  let (withFirst, one) ← placeInHand setFaceDown payer first
  let (ready, two) ← placeInHand withFirst payer second
  let waiting ← orderEndTrigger ready
  let choose (id : ObjId) : Action := ⟨.player payer, .pickShuffleCard (some id)⟩
  let done : Action := ⟨.player payer, .pickShuffleCard none⟩
  let picked ← runActions waiting [choose two, choose hidden, choose one]
  let (completed, _) ← applyFrame picked done
  let deck := completed.zone (.player payer .deck)
  return (waiting.obj? token).isNone && !(legalActions waiting).contains done &&
    (view opponent waiting).selectionChoices.isEmpty && (view payer waiting).selectionChoices.length == 3 &&
    (legalActions picked).contains done && deck.head? == some top &&
    deck.filterMap (fun id => (completed.cardDefOf? id).map (·.id)) == [upper.id, second.id, arsenal.id, first.id] &&
    (completed.zone (.player payer .hand)).isEmpty && (completed.zone (.player payer .arsenal)).isEmpty

#guard inertiaOrder == some true

private def frailtyPower (zone : ZoneKind) (afflictedOwner : PlayerId) : Option Nat := do
  let disease := FabCards.OUT.OUT_235
  let card := if zone == .weapon then FabCards.WTR.WTR_078 else FabCards.CRU.CRU_192_R
  let withEnergy := (sandbox [disease, card]).setPool payer { resources := 4, actionPoints := 1 }
  let (afflicted, _) ← placeCard withEnergy afflictedOwner .permanent disease
  let (twice, _) ← placeCard afflicted afflictedOwner .permanent disease
  let (ready, id) ← placeCard twice payer zone card
  let action := if zone == .weapon then ActionKind.attackWeapon id else .playCard id
  let attacked ← runActions ready (⟨.player payer, action⟩ :: passBoth)
  let link ← attacked.combat.bind CombatChain.activeLink?
  return linkAttackPower attacked link

#guard frailtyPower .hand payer == some 6
#guard frailtyPower .arsenal payer == some 4
#guard frailtyPower .arsenal opponent == some 6
#guard frailtyPower .weapon payer == some 0
#guard frailtyPower .weapon opponent == some 1

private def frailtyEnd : Option Bool := do
  let disease := FabCards.OUT.OUT_235
  let (ours, own) ← placeCard (sandbox [disease]) payer .permanent disease
  let (ready, theirs) ← placeCard ours opponent .permanent disease
  let completed ← orderEndTrigger ready
  return (completed.obj? own).isNone && (completed.obj? theirs).isSome

#guard frailtyEnd == some true

private def bloodrotPayment (pitch : Bool) : Option Bool := do
  let disease := FabCards.OUT.OUT_234
  let blue := fixture "bloodrot-payment-pitch"
  let start := (sandbox [disease, blue]).setPool payer { resources := if pitch then 0 else 4 }
  let (afflicted, token) ← placeCard start payer .permanent disease
  let (ready, hand) ← placeInHand afflicted payer blue
  let waiting ← orderEndTrigger ready
  let pay : Action := ⟨.player payer, .pickMay true⟩
  let (committed, _) ← applyFrame waiting pay
  let (paid, _) ← microStep committed
  let settled ← if !pitch then some paid else do
    let action : Action := ⟨.player payer, .pitchCard hand⟩
    if !(legalActions paid).contains action then none else do
      let (pitching, _) ← applyFrame paid action
      (microStep pitching).map Prod.fst
  return (waiting.obj? token).isNone && (legalActions waiting).contains pay &&
    settled.lifeOf payer == 20 && (settled.poolOf payer).resources == (if pitch then 0 else 1) &&
    (settled.zone (.player payer .pitch)).length == (if pitch then 1 else 0)

#guard bloodrotPayment false == some true
#guard bloodrotPayment true == some true

private def bloodrotDecline (prevent : Bool) : Option Bool := do
  let disease := FabCards.OUT.OUT_234
  let (ready, token) ← placeCard (sandbox [disease]) payer .permanent disease
  let shielded := if prevent then
    (execPrim ready payer token [] (.preventDamageOnce .controller (.const 1))).1 else ready
  let waiting ← orderEndTrigger shielded
  let pay : Action := ⟨.player payer, .pickMay true⟩
  let decline : Action := ⟨.player payer, .pickMay false⟩
  let (finished, events) ← (step 64 waiting decline).toOption
  let dealt := if prevent then 1 else 2
  return (waiting.obj? token).isNone && !(legalActions waiting).contains pay &&
    (legalActions waiting).contains decline && events.contains (.damageDealt payer .generic dealt) &&
    finished.lifeOf payer == 20 - Int.ofNat dealt && finished.lifeOf opponent == 20

#guard bloodrotDecline false == some true
#guard bloodrotDecline true == some true

private def reactionPhase (reaction : CardDef) (cards : List CardDef) (infected : Bool) :
    Option (GameState × ObjId) := do
  let disease := FabCards.OUT.OUT_236
  let attack := FabCards.CRU.CRU_192_R
  let funded := (sandbox (attack :: reaction :: disease :: cards)).setPool payer
    { resources := 4, actionPoints := 1 }
  let started ← if infected then (placeCard funded opponent .permanent disease).map Prod.fst else some funded
  let (armed, attacker) ← placeInHand started payer attack
  let (ready, reactionId) ← placeInHand armed payer reaction
  let defending ← runActions ready (⟨.player payer, .playCard attacker⟩ :: (passBoth ++ passBoth))
  let reacting ← runActions defending (⟨.player opponent, .defendDone⟩ :: passBoth)
  return (reacting, reactionId)

private def sickeningRot (infected pay : Bool) : Option Bool := do
  let (reacting, reaction) ← reactionPhase FabCards.MPA.MPA_058_B [] infected
  let funded := reacting.setPool opponent { resources := 4 }
  let resolved ← runActions funded (⟨.player payer, .playCard reaction⟩ :: passBoth)
  let answer : Action := ⟨.player opponent, .pickMay pay⟩
  if !infected then
    return !(legalActions resolved).contains answer && resolved.lifeOf opponent == 20
  else
    let .chooseEffectPayment payment :: _ := resolved.pending | none
    let done ← runActions resolved [answer]
    return payment.payer == opponent && payment.controller == payer &&
      !(legalActions resolved).contains ⟨.player payer, .pickMay pay⟩ &&
      done.lifeOf opponent == (if pay then 20 else 18) && done.lifeOf payer == 20 &&
      (done.poolOf opponent).resources == (if pay then 1 else 4)

#guard sickeningRot false false == some true
#guard sickeningRot true true == some true
#guard sickeningRot true false == some true

private def sickeningExhaustion : Option Bool := do
  let first := fixture "first-arsenal"
  let second := fixture "second-arsenal"
  let handCard := fixture "retained-hand"
  let horizon := FabCards.ELE.ELE_213
  let (reacting, reaction) ← reactionPhase FabCards.MPA.MPA_057_B [first, second, handCard, horizon] true
  let (withHorizon, _) ← placeCard reacting opponent .head horizon
  let (withFirst, one) ← placeCard withHorizon opponent .arsenal first
  let (withSecond, two) ← placeCard withFirst opponent .arsenal second
  let (ready, hand) ← placeInHand withSecond opponent handCard
  let waiting ← runActions ready (⟨.player payer, .playCard reaction⟩ :: passBoth)
  let selected ← runActions waiting [⟨.player opponent, .pickShuffleCard (some two)⟩,
    ⟨.player opponent, .pickShuffleCard (some one)⟩]
  let (after, _) ← applyFrame selected ⟨.player opponent, .pickShuffleCard none⟩
  let deck := after.zone (.player opponent .deck)
  return (after.zone (.player opponent .arsenal)).isEmpty &&
    after.zone (.player opponent .hand) == [hand] &&
    deck.filterMap (fun id => (after.cardDefOf? id).map (·.id)) == [second.id, first.id]

#guard sickeningExhaustion == some true

private inductive ReactionUse where
  | none
  | card
  | equipment
  | unpayable
deriving DecidableEq

private def sneakingDisease (attack token : CardDef) (reactionUse : ReactionUse) (hit : Bool) : Option Bool := do
  let reaction := FabCards.MPA.MPA_057_B
  let equipment := FabCards.OUT.OUT_181
  let funded := (sandbox [attack, reaction, equipment, token]).setPool payer { resources := 6, actionPoints := 1 }
  let (withEquipment, armor) ← placeCard funded payer .arms equipment
  let (withReaction, reactionId) ← placeInHand withEquipment payer reaction
  let (ready, attackId) ← placeInHand withReaction payer attack
  let defending ← runActions ready (⟨.player payer, .playCard attackId⟩ :: (passBoth ++ passBoth))
  let reacting ← runActions defending (⟨.player opponent, .defendDone⟩ :: passBoth)
  let link ← reacting.combat.bind CombatChain.activeLink?
  let live ← link.attack
  let after ← match reactionUse with
    | .none => some reacting
    | .card => runActions reacting (⟨.player payer, .playCard reactionId⟩ :: passBoth)
    | .equipment => runActions reacting (⟨.player payer, .activateAbility armor 0 (some live)⟩ :: passBoth)
    | .unpayable => runActions (reacting.setPool payer {}) [⟨.player payer, .playCard reactionId⟩]
  let guarded := if hit then after else
    (execPrim after opponent live [] (.preventDamageOnce .controller (.const 10))).1
  let damaged ← runActions guarded passBoth
  let result ← damaged.combat.bind CombatChain.activeLink?
  let expected := reactionUse == .card || reactionUse == .equipment
  if result.attackReactionUsed != expected || result.hit != hit then none
  else if !expected || !hit then return damaged.pendingTriggers.isEmpty
  else
    let [trigger] ← some damaged.pendingTriggers | none
    let created ← runActions damaged ([⟨.player payer, .pickTriggerStart payer⟩,
      ⟨.player payer, .pickTrigger trigger.id⟩] ++ passBoth)
    return controlledPermanentCount created opponent token.id == 1 &&
      controlledPermanentCount created payer token.id == 0

#guard sneakingDisease FabCards.MPA.MPA_043_R FabCards.OUT.OUT_236 .card true == some true
#guard sneakingDisease FabCards.MPA.MPA_044_R FabCards.OUT.OUT_234 .equipment true == some true
#guard sneakingDisease FabCards.MPA.MPA_045_R FabCards.OUT.OUT_235 .card true == some true
#guard sneakingDisease FabCards.MPA.MPA_045_R FabCards.OUT.OUT_235 .none true == some true
#guard sneakingDisease FabCards.MPA.MPA_045_R FabCards.OUT.OUT_235 .unpayable true == some true
#guard sneakingDisease FabCards.MPA.MPA_045_R FabCards.OUT.OUT_235 .equipment false == some true

private def plagueMask : Option Bool := do
  let mask := FabCards.MPA.AMO_003
  let disease := FabCards.OUT.OUT_234
  let gold := FabCards.DYN.DYN_243
  let (ready, id) ← placeCard (sandbox [mask, disease, gold]) payer .head mask
  let protectedState ← runActions ready (⟨.player payer, .activateAbility id 0 none⟩ :: passBoth)
  let denied := (execPrim protectedState opponent id [] (.createToken .opposingHero disease.id 1)).1
  let other := (execPrim denied opponent id [] (.createToken .controller disease.id 1)).1
  let unrelated := (execPrim other payer id [] (.createToken .controller gold.id 1)).1
  let expired := (execPrim unrelated.finishTurnEffects opponent id [] (.createToken .opposingHero disease.id 1)).1
  return (protectedState.obj? id).isNone && controlledPermanentCount denied payer disease.id == 0 &&
    controlledPermanentCount other opponent disease.id == 1 && controlledPermanentCount unrelated payer gold.id == 1 &&
    controlledPermanentCount expired payer disease.id == 1

#guard plagueMask == some true

private def viralAccelerant : Option Bool := do
  let frailty := FabCards.OUT.OUT_235
  let pox := FabCards.OUT.OUT_234
  let gold := FabCards.DYN.DYN_243
  let reaction := FabCards.MPA.MPA_063_B
  let (ready, id) ← reactionPhase reaction [frailty, pox, gold] true
  let doubled := createTokens (createTokens ready payer frailty.id 2) payer pox.id 1
  let withGold := createTokens doubled payer gold.id 1
  let alreadyInfected := createTokens withGold opponent frailty.id 1
  let resolved ← runActions alreadyInfected (⟨.player payer, .playCard id⟩ :: passBoth)
  return controlledPermanentCount resolved payer frailty.id == 2 &&
    controlledPermanentCount resolved opponent frailty.id == 2 &&
    controlledPermanentCount resolved opponent pox.id == 1 &&
    controlledPermanentCount resolved opponent gold.id == 0

#guard viralAccelerant == some true

private def sickeningWeakness (infected : Bool) : Option Bool := do
  let reaction := FabCards.MPA.MPA_059_B
  let later := FabCards.MPW.MPW_096_R
  let attack := FabCards.CRU.CRU_192_R
  let disease := FabCards.OUT.OUT_236
  let initial := (sandbox [reaction, later, attack, disease]).setPool payer { resources := 5, actionPoints := 1 }
  let board := if infected then createTokens initial opponent disease.id 1 else initial
  let (withAttack, original) ← placeInHand board payer attack
  let (withReaction, weakness) ← placeInHand withAttack payer reaction
  let (withBlock, early) ← placeInHand withReaction opponent attack
  let (ready, response) ← placeInHand withBlock opponent later
  let declared ← runActions ready (⟨.player payer, .playCard original⟩ :: (passBoth ++ passBoth))
  let defend : List Action := [⟨.player opponent, .defendCard early⟩, ⟨.player opponent, .defendDone⟩]
  let reacting ← runActions declared (defend ++ passBoth)
  let weakened ← runActions reacting (⟨.player payer, .playCard weakness⟩ :: passBoth)
  let responded ← runActions weakened [⟨.player payer, .pass⟩, ⟨.player opponent, .playCard response⟩,
    ⟨.player opponent, .pass⟩, ⟨.player payer, .pass⟩]
  let link ← responded.combat.bind CombatChain.activeLink?
  let finished ← runActions responded passBoth
  return link.defending.length == 2 &&
    link.defending.all (fun id => objEffectiveDefense responded id == some (if infected then 2 else 3)) &&
    linkTotalDefense responded link == (if infected then 4 else 6) &&
    finished.lifeOf opponent == (if infected then 18 else 20)

#guard sickeningWeakness true == some true
#guard sickeningWeakness false == some true

private def diseaseTrap (trap token attack : CardDef) (useReaction shouldTrigger : Bool) : Option Bool := do
  let gloves := FabCards.OUT.OUT_181
  let funded := (sandbox [trap, token, attack, gloves]).setPool payer { resources := 5, actionPoints := 1 }
  let start := funded.setPool opponent { resources := 3 }
  let (withTrap, card) ← placeInHand start opponent trap
  let (withGloves, armor) ← placeCard withTrap payer .arms gloves
  let (ready, attacker) ← placeInHand withGloves payer attack
  let declaring ← runActions ready (⟨.player payer, .playCard attacker⟩ :: (passBoth ++ passBoth))
  let reacting ← runActions declaring (⟨.player opponent, .defendDone⟩ :: passBoth)
  let live ← (reacting.combat.bind CombatChain.activeLink?).bind (·.attack)
  let modified ← if useReaction then
      runActions reacting (⟨.player payer, .activateAbility armor 0 (some live)⟩ :: passBoth)
    else some reacting
  let defended ← runActions modified [⟨.player payer, .pass⟩, ⟨.player opponent, .playCard card⟩,
    ⟨.player opponent, .pass⟩, ⟨.player payer, .pass⟩]
  if !shouldTrigger then return defended.pendingTriggers.isEmpty
  else
    let [trigger] ← some defended.pendingTriggers | none
    let resolved ← runActions defended ([⟨.player payer, .pickTriggerStart payer⟩,
      ⟨.player opponent, .pickTrigger trigger.id⟩] ++ passBoth)
    return controlledPermanentCount resolved payer token.id == 1 &&
      controlledPermanentCount resolved opponent token.id == 0

#guard diseaseTrap FabCards.OUT.OUT_171_R FabCards.OUT.OUT_234 FabCards.CRU.CRU_192_R true true == some true
#guard diseaseTrap FabCards.OUT.OUT_171_R FabCards.OUT.OUT_234 FabCards.CRU.CRU_192_R false false == some true
#guard diseaseTrap FabCards.OUT.OUT_172_R FabCards.OUT.OUT_235 FabCards.UPR.UPR_066_R false true == some true
#guard diseaseTrap FabCards.OUT.OUT_172_R FabCards.OUT.OUT_235 FabCards.CRU.CRU_192_R false false == some true
#guard diseaseTrap FabCards.OUT.OUT_173_R FabCards.OUT.OUT_236 FabCards.CRU.CRU_192_R true true == some true
#guard diseaseTrap FabCards.OUT.OUT_173_R FabCards.OUT.OUT_236 FabCards.CRU.CRU_192_R false false == some true

end FabTest.DiseaseSimulations

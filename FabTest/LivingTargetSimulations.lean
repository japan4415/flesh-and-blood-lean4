module

import FabCards.UPR
import FabCards.WTR
import FabCards.MON
import FabTest.CruSimulationFixtures
meta import FabCards.UPR
meta import FabCards.WTR
meta import FabCards.MON
meta import FabTest.CruSimulationFixtures

namespace FabTest.LivingTargetSimulations

open Fab FabTest.CruSimulationFixtures

private def wizard := FabCards.UPR.Meta.UPR_102_meta
private def otherHero := FabCards.WTR.WTR_001

private def setup (cards : List CardDef) : Option (GameState × ObjId × ObjId) := do
  let initial : GameState :=
    { config := .ccDuel, cards := ⟨wizard :: otherHero :: cards⟩, turn := 3, active := some payer
      turnOrder := [payer, opponent], phase := .actionPhase, pending := [.priority payer 0] }
  let funded := ((initial.setLife payer 20).setLife opponent 20).setPool payer
    { resources := 10, actionPoints := 2 }
  let (ours, self) ← placeCard funded payer .hero wizard
  let (both, opposing) ← placeCard ours opponent .hero otherHero
  return (both, self, opposing)

private def announce (s : GameState) (spell : CardDef) : Option GameState := do
  let (ready, id) ← placeInHand s payer spell
  runActions ready [⟨.player payer, .playCard id⟩]

private def heroTarget (spell : CardDef) (damage : Nat) (ownHero : Bool) : Option Bool := do
  let (board, self, opposing) ← setup [spell]
  let declaring ← announce board spell
  let target := if ownHero then self else opposing
  let defended := if ownHero then payer else opponent
  let settled ← runActions declaring (⟨.player payer, .pickObjectTarget target⟩ :: passBoth)
  return settled.lifeOf defended == 20 - Int.ofNat damage &&
    settled.arcaneDamageDealtTo payer defended == damage &&
    settled.hasDealtArcaneDamage payer true == !ownHero

#guard [ (FabCards.UPR.UPR_127_R, 4), (FabCards.UPR.UPR_128_Y, 3), (FabCards.UPR.UPR_129_B, 2),
         (FabCards.UPR.UPR_130_R, 3), (FabCards.UPR.UPR_131_Y, 2), (FabCards.UPR.UPR_132_B, 1),
         (FabCards.UPR.UPR_133_R, 5), (FabCards.UPR.UPR_134_Y, 4), (FabCards.UPR.UPR_135_B, 3),
         (FabCards.UPR.UPR_173_R, 3), (FabCards.UPR.UPR_174_Y, 2), (FabCards.UPR.UPR_175_B, 1) ].all
  fun (spell, damage) => heroTarget spell damage false == some true

#guard heroTarget FabCards.UPR.UPR_173_R 3 true == some true

private def ally (baseLife : Int) : CardDef :=
  { id := ⟨"living-card-fixture"⟩
    front := { name := "Test ally", types := [.action], subtypes := [.ally], life := some baseLife } }

private def allyTarget (baseLife : Int) (removeBeforeResolution : Bool) : Option Bool := do
  let spell := FabCards.UPR.UPR_173_R
  let creature := ally baseLife
  let (board, _, _) ← setup [spell, creature]
  let (withAlly, target) ← placeCard board opponent .permanent creature
  let (withHidden, hidden) ← placeCard withAlly opponent .permanent creature
  let ready := updateSingleObject withHidden hidden (fun o => { o with faceDown := true })
  let declaring ← announce ready spell
  let selected ← runActions declaring [⟨.player payer, .pickObjectTarget target⟩]
  let resolving := if removeBeforeResolution then (destroyObjToGraveyard selected target).1 else selected
  let (settled, events) ← (step 64 (← runActions resolving [⟨.player payer, .pass⟩]) ⟨.player opponent, .pass⟩).toOption
  let eligible := (legalActions declaring).contains ⟨.player payer, .pickObjectTarget target⟩ &&
    !(legalActions declaring).contains ⟨.player payer, .pickObjectTarget hidden⟩
  let recorded := settled.arcaneDamageThisTurn.any fun damage => damage.permanentTarget == some target
  if removeBeforeResolution then return eligible && !recorded && settled.lifeOf opponent == 20
  else
    let remains := if baseLife > 3 then (settled.obj? target).bind (·.life) == some (baseLife - 3)
      else (settled.obj? target).isNone && (settled.zone (.player opponent .graveyard)).length == 1
    return eligible && remains && recorded && events.contains (.damageDealtToLivingCard target .arcane 3) &&
      settled.arcaneDamageDealtTo payer opponent == 0 && settled.hasDealtArcaneDamage payer false &&
      !settled.hasDealtArcaneDamage payer true && settled.lifeOf opponent == 20

#guard allyTarget 4 false == some true
#guard allyTarget 3 false == some true
#guard allyTarget 3 true == some true

private def allyEnters : Option Bool := do
  let spell := FabCards.UPR.UPR_175_B
  let creature := ally 3
  let (board, _, _) ← setup [spell, creature]
  let (ready, hand) ← placeInHand board payer creature
  let permanent ← runActions ready (⟨.player payer, .playCard hand⟩ :: passBoth)
  let [target] ← some (permanent.zone (.player payer .permanent)) | none
  let declaring ← announce permanent spell
  let damaged ← runActions declaring (⟨.player payer, .pickObjectTarget target⟩ :: passBoth)
  let (reset, _) ← microStep { damaged with pending := [.endTurnCleanup payer] }
  return (damaged.obj? target).bind (·.life) == some 2 && (reset.obj? target).bind (·.life) == some 3 &&
    damaged.lifeOf payer == 20 && damaged.arcaneDamageDealtTo payer payer == 0

#guard allyEnters == some true

private def heroWard : Option Bool := do
  let spell := FabCards.UPR.UPR_132_B
  let ward := FabCards.MON.MON_104
  let (board, _, hero) ← setup [spell, ward]
  let protectedHero := createTokens board opponent ward.id 1
  let declaring ← announce protectedHero spell
  let resolved ← runActions declaring (⟨.player payer, .pickObjectTarget hero⟩ :: passBoth)
  return resolved.lifeOf opponent == 20 && resolved.arcaneDamageThisTurn.isEmpty &&
    (resolved.zone (.player opponent .permanent)).isEmpty

#guard heroWard == some true

private def cancellingTargetChoice : Option Bool := do
  let spell := FabCards.UPR.UPR_130_R
  let (board, _, _) ← setup [spell]
  let (ready, id) ← placeInHand board payer spell
  let choosing ← runActions ready [⟨.player payer, .playCard id⟩]
  let cancelled ← runActions choosing [⟨.player payer, .cancelPlay⟩]
  return cancelled.zone (.player payer .hand) == [id] && cancelled.zone .stack == [] &&
    cancelled.poolOf payer == ready.poolOf payer && cancelled.pending == ready.pending

#guard cancellingTargetChoice == some true

private def ashwingProtection : Option Bool := do
  let spell := FabCards.UPR.UPR_132_B
  let ashwing := FabCards.UPR.UPR_042
  let (board, _, hero) ← setup [spell, ashwing]
  let protectedHero := createTokens (board.setPool opponent { resources := 1 }) opponent ashwing.id 1
  let [token] ← some (protectedHero.zone (.player opponent .permanent)) | none
  let declaring ← announce protectedHero spell
  let aimedAtHero ← runActions declaring (⟨.player payer, .pickObjectTarget hero⟩ :: passBoth)
  let effect ← (arcaneBarrierEffects aimedAtHero opponent).find? (·.source == token)
  let prevented ← runActions aimedAtHero [⟨.player opponent, .pickReplacement (some effect.id)⟩]
  let aimedAtAlly ← runActions declaring (⟨.player payer, .pickObjectTarget token⟩ :: passBoth)
  return prevented.lifeOf opponent == 20 && (prevented.poolOf opponent).resources == 0 &&
    (prevented.obj? token).isSome && (aimedAtAlly.obj? token).isNone &&
    aimedAtAlly.lifeOf opponent == 20 && (aimedAtAlly.poolOf opponent).resources == 1

#guard ashwingProtection == some true

end FabTest.LivingTargetSimulations

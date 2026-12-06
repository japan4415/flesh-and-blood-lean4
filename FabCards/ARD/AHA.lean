module

public import FabCards.ARD.Meta
public import FabCards.MPW
public import FabCards.WTR

/-!
# Armory Deck Origins - Hala (`AHA`)

Effect IR overrides for the logical cards first printed in Armory Deck Origins - Hala (2026-04-17).
-/

@[expose] public section

namespace FabCards.ARD.AHA

open Fab FabCards.ARD.Meta

/-- The controller controls a Flurry token. -/
def controlsFlurry : Condition := .controlledPermanentCountGe { nameIn := ["Flurry"] } 1

/-- Silverstride Dodgers gains defense while a Flurry token is controlled. -/
def AHA_006 : CardDef :=
  { WTR.draftCard AHA_006_meta [.static_ (some controlsFlurry) .self_ (.addDefense (.const 1))]
    with status := .full }

/-- Brimming Blade sharpens a controlled sword twice. -/
def AHA_011_R : CardDef :=
  { WTR.draftCard AHA_011_R_meta [] (some {
      targets := [{ kind := .weapon .controller, filter := { subtypes := [.sword] } }]
      body := .seqL [.prim (.sharpen (.slot 0)), .prim (.sharpen (.slot 0))] })
    with status := .full }

/-- Flurry Foot Dance gains defense while defending with a Flurry token controlled. -/
def AHA_016_Y : CardDef :=
  { WTR.draftCard AHA_016_Y_meta [
      .static_ (some (.and_ .sourceDefending controlsFlurry)) .self_ (.addDefense (.const 2)) ]
    with status := .full }

/-- Indefensibly Honed sharpens a sword and rewards a third counter with a defended trigger. -/
def AHA_023_B : CardDef :=
  let reward := Effect.grant (.nextAttackFromPermanent (.slot 0))
    (.grantTrigger (.onDefendedThreshold 1) none
      (.prim (.dealDamage .generic .defendingHero (.const 1)))) .thisTurn
  { MPW.sharpenSword AHA_023_B_meta 3 reward with status := .full }

/-- Anticipating Gaze trades a sword's power counter for a card. -/
def AHA_003 : CardDef :=
  { WTR.draftCard AHA_003_meta [
      .triggered (.onControlledWeaponHitMatching { subtypes := [.sword] }) false none none {
        body := .prim (.choosePermanentCounterRemoval .controller .plusOnePower
          { subtypes := [.sword] } (optional := true) (count := .const 1)
          (equippedOnly := true) (reward := some (.destroySourceThenDraw 1))) } ]
    with status := .full }

/-- Polished Blade spends +1 power counters on the attacking sword for X + 1 modes. -/
def AHA_009_R : CardDef :=
  let swordAttack : CardFilter := {
    isWeaponAttack := true, subtypes := [.sword], requiresOnCombatChain := true }
  let nextSword : CardFilter := { isWeaponAttack := true, subtypes := [.sword] }
  let target := [{ kind := .attackOnChainOrQueue, filter := swordAttack }]
  let sword := ModScope.obj (.slot 0)
  let play : EffectDef := {
    variableCounterCost := some .plusOnePower
    playModesXPlusOne := true
    modes := [
      { label := some "Go again", targets := target
        body := .grant sword (.grantKeyword .goAgain) .thisChainLink },
      { label := some "Attack again", targets := target
        body := .grant sword .additionalWeaponAttack .thisTurn },
      { label := some "Cost less", targets := target
        body := .grant (.nextAttack nextSword) (.modifyCost (-1)) .thisTurn } ] }
  { AHA_009_R_meta with
    front := { AHA_009_R_meta.front with playEffect := some play }
    status := .full }

/-- Reverent Rerebrace replaces a Zenith Blade sharpen with a paid additional sharpen. -/
def AHA_005 : CardDef :=
  { WTR.draftCard AHA_005_meta [
      .replacement .standard (.wouldSharpen { nameIn := ["Zenith Blade"] }) {
        body := .nop } ]
    with status := .full }

/-- Cards in this product whose effect IR is transcribed. -/
def overrides : List CardDef := [AHA_003, AHA_005, AHA_006, AHA_009_R, AHA_011_R, AHA_016_Y, AHA_023_B]

/-- Logical cards first printed in Armory Deck Origins - Hala. -/
def ahaCards : List CardDef :=
  [
    AHA_003_meta, AHA_005_meta, AHA_006_meta, AHA_009_R_meta, AHA_011_R_meta, AHA_016_Y_meta,
    AHA_023_B_meta
  ].map fun base => (overrides.find? (fun card => card.id == base.id)).getD base

end FabCards.ARD.AHA

end

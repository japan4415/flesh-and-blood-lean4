module

public import FabCards.ARD.Meta
public import FabCards.WTR

/-!
# Armory Deck - Pleiades (`APS`)

Effect IR overrides for the logical cards first printed in Armory Deck - Pleiades (2025-09-19).
-/

@[expose] public section

namespace FabCards.ARD.APS

open Fab FabCards.ARD.Meta

/-- Control at least three suspense auras. -/
def suspenseAuras3 : Condition :=
  .controlledPermanentCountGe { subtypes := [.aura], keywords := [.suspense] } 3

/-- Moment Maker grows and cheers on hit while three suspense auras are controlled. -/
def APS_003 : CardDef :=
  { WTR.draftCard APS_003_meta [
      WTR.weaponAttackAbility 3,
      .static_ (some suspenseAuras3) .self_ (.addPower (.const 2)),
      .triggered .onHitHero false none (some suspenseAuras3) {
        body := .prim (.crowdRespond (.player .controller) .cheer) } ]
    with status := .full }

/-- Boulder Drop Crushes a card from the defending hero's hand onto their deck. -/
def APS_008_R : CardDef :=
  { WTR.draftCard APS_008_R_meta [
      .triggered .onCrush false none none {
        body := .prim (.putHandOnTop .defendingHero (.const 1)) } ]
    with status := .full }

/-- Superstar cheers the crowd when it enters or leaves the arena. -/
def APS_024_B : CardDef :=
  { WTR.draftCard APS_024_B_meta [
      .triggered .onEnterArena false none none {
        body := .prim (.crowdRespond (.player .controller) .cheer) },
      .triggered .onLeaveArena false none none {
        body := .prim (.crowdRespond (.player .controller) .cheer) } ]
    with status := .full }

/-- Standing Ovation takes an extra turn on hit when three suspense auras left this turn. -/
def APS_019_B : CardDef :=
  { WTR.draftCard APS_019_B_meta [
      .triggered .onHitHero false none (some (.aurasLeftArenaThisTurn .suspense 3)) {
        body := .seqL [
          .prim (.heroGroup .scheduleExtraTurn),
          .onPlayerEndPhase .controller
            (.prim (.heroGroup (.refillHandOf .defendingHero))) ] } ]
    with status := .full }

/-- Cards in this product whose effect IR is transcribed. -/
def overrides : List CardDef := [APS_003, APS_008_R, APS_019_B, APS_024_B]

/-- Logical cards first printed in Armory Deck - Pleiades. -/
def apsCards : List CardDef :=
  [
    APS_003_meta, APS_008_R_meta, APS_019_B_meta, APS_024_B_meta
  ].map fun base => (overrides.find? (fun card => card.id == base.id)).getD base

end FabCards.ARD.APS

end

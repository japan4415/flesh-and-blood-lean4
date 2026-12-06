module

public import FabCards.ARD.Meta
public import FabCards.ELE
public import FabCards.WTR

/-!
# Armory Deck Origins - Jarl Vetreiði (`AJV`)

Effect IR overrides for the logical cards first printed in Armory Deck Origins - Jarl Vetreiði (2024-11-29).
-/

@[expose] public section

namespace FabCards.ARD.AJV

open Fab FabCards.ARD.Meta

/-- Ollin Ice Cap creates a Frostbite under the attacking hero when an Ice card defends too. -/
def AJV_004 : CardDef :=
  { WTR.defendTogether AJV_004_meta [{ filter := { supertypes := [.talent .ice] } }]
      (.prim (.createToken .attackingHero ELE.ELE_111.id 1)) with status := .full }

/-- Tectonic Crust creates a Seismic Surge when an Earth card defends too. -/
def AJV_005 : CardDef :=
  { WTR.defendTogether AJV_005_meta [{ filter := { supertypes := [.talent .earth] } }]
      (.prim (.createToken .controller WTR.WTR_075.id 1)) with status := .full }

/-- Root-Bound Trunks creates an Embodiment of Earth when an aura defends too. -/
def AJV_007 : CardDef :=
  { WTR.defendTogether AJV_007_meta [{ filter := { subtypes := [.aura] } }]
      (.prim (.createToken .controller ELE.ELE_109.id 1)) with status := .full }

/-- Gauntlets of the Boreal Domain pay off the pitch of an Earth or Ice card for Mangle attacks. -/
def AJV_006 : CardDef :=
  let mangle : ModScope := .allAttacks { nameIn := ["Mangle"] }
  { WTR.draftCard AJV_006_meta [
      .activated .action true { resources := 2 } [] none true {
        body := .seqL [
          .ifThen (.pitchedForCurrentPlay { supertypes := [.talent .earth] })
            (.grant mangle (.addPower (.const 2)) .thisTurn) .nop,
          .ifThen (.pitchedForCurrentPlay { supertypes := [.talent .ice] })
            (.grant mangle (.grantKeyword .dominate) .thisTurn) .nop ] } ]
    with status := .full }

/-- Crumble to Eternity weakens an equipment and turns into dominate on the next action phase. -/
def AJV_018_B : CardDef :=
  { WTR.draftCard AJV_018_B_meta [
      .triggered .onEnterArena false none none {
        targets := [{ kind := .anyEquipment }]
        body := .may (.prim (.addCounter (.slot 0) .minusOneDefense (.const 1))) .nop },
      .triggered .onStartOfActionPhase false none none {
        body := .seqL [
          .prim (.destroy .self_),
          .grant (.nextAttack .any) (.grantKeyword .dominate) .thisTurn ] } ]
    with status := .full }

/-- Frozen to Death destroys a damaged equipment when fused and creates a Frostbite. -/
def AJV_020_B : CardDef :=
  { WTR.draftCard AJV_020_B_meta [] (some {
      targets := [{ kind := .equipmentWithCounter .defendingHero .minusOneDefense, minCount := 0 }]
      body := .seqL [
        .ifThen .fusedForPlay (.prim (.destroy (.slot 0))) .nop,
        .prim (.createToken .defendingHero ELE.ELE_111.id 1) ] })
    with status := .full }

/-- Unforgetting Unforgiving searches a Mangle when the attacker's equipment is damaged. -/
def AJV_013_R : CardDef :=
  { WTR.draftCard AJV_013_R_meta [
      .triggered .onDefend false none
        (some (.attackingHeroEquipmentCounterGe .minusOneDefense 1)) {
        body := .may (.prim (.searchDeck .controller { nameIn := ["Mangle"] } (some 1)
          .banished false (some .nextActionPhase))) .nop } ]
    with status := .full }

/-- Summit attacks for six, creates a Frostbite on hit, and gains Heavy power when alone. -/
def AJV_002 : CardDef :=
  { WTR.draftCard AJV_002_meta [
      WTR.weaponAttackAbility 6,
      .triggered .onHitHero false none none {
        body := .prim (.createToken .defendingHero ELE.ELE_111.id 1) },
      .static_ (some (.weaponZoneCountEq 1)) .self_ (.addPower (.const 2)) ]
    with status := .full }

/-- Channel Mount Isen drains each hero based on the Frostbites in their equipment zones. -/
def AJV_017_B : CardDef :=
  let frostbite : CardFilter := { nameIn := ["Frostbite"] }
  let drain : Effect := .prim (.loseLife .turnPlayer (.equippedCount .turnPlayer frostbite))
  { WTR.draftCard AJV_017_B_meta [
      .triggered .onStartOfTurn false none none { body := drain },
      .triggered .onOpponentStartOfTurn false none none { body := drain } ]
    with status := .full }

/-- Cards in this product whose effect IR is transcribed. -/
def overrides : List CardDef :=
  [AJV_002, AJV_004, AJV_005, AJV_006, AJV_007, AJV_013_R, AJV_017_B, AJV_018_B, AJV_020_B]

/-- Logical cards first printed in Armory Deck Origins - Jarl Vetreiði. -/
def ajvCards : List CardDef :=
  [
    AJV_002_meta, AJV_004_meta, AJV_005_meta, AJV_006_meta, AJV_007_meta, AJV_013_R_meta,
    AJV_017_B_meta, AJV_018_B_meta, AJV_020_B_meta
  ].map fun base => (overrides.find? (fun card => card.id == base.id)).getD base

end FabCards.ARD.AJV

end

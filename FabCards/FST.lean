module

public import FabCards.FST.Meta
public import FabCards.WTR
public import FabCards.TCC
public import FabCards.ELE

@[expose] public section

namespace FabCards.FST

open Fab FabCards.FST.Meta

/-- Fry, red, uses printed Go Again. -/
def AUR_008_R : CardDef := { AUR_008_R_meta with status := .full }

/-- Fry, yellow, uses printed Go Again. -/
def AUR_016_Y : CardDef := { AUR_016_Y_meta with status := .full }

/-- Sizzle strengthens the next Lightning or Elemental attack. -/
def sizzle (base : CardDef) (power : Int) : CardDef :=
  WTR.nextMatchingAttackPower base { anySupertypes := [.talent .lightning, .talent .elemental] } power

/-- Sizzle, red. -/
def AUR_014_R : CardDef := { sizzle AUR_014_R_meta 3 with status := .full }

/-- Sizzle, yellow. -/
def AUR_021_Y : CardDef := { sizzle AUR_021_Y_meta 2 with status := .full }

/-- Install prevention for the next damage event. -/
def nextDamage (base : CardDef) (amount : Nat) : CardDef :=
  WTR.draftCard base [] (some { body := .prim (.preventDamageOnce .controller (.const amount)) })

/-- Cloud Cover creates a two-point damage shield. -/
def AUR_023_Y : CardDef := { nextDamage AUR_023_Y_meta 2 with status := .full }

/-- Sigil of Shelter, yellow, creates a two-point damage shield. -/
def TER_020_Y : CardDef := { nextDamage TER_020_Y_meta 2 with status := .full }

/-- Sigil of Shelter, blue, creates a one-point damage shield. -/
def TER_026_B : CardDef := { nextDamage TER_026_B_meta 1 with status := .full }

/-- Canopy Shelter's defense creates Might. -/
def TER_027_B : CardDef := { WTR.draftCard TER_027_B_meta [.triggered .onDefend false none none {
    body := .prim (.createToken .controller TCC.TCC_105.id 1) }] with status := .full }

/-- An Earth card pitched toward this exact layer enables its Earth Bond (CR 5.1.7). -/
def pitchedEarth : Condition := .pitchedForCurrentPlay { supertypes := [.talent .earth] }

/-- Bracken Rap creates a Might when it attacks after paying with an Earth pitch. -/
def brackenRap (base : CardDef) : CardDef :=
  WTR.draftCard base [.triggered .onAttack false none (some pitchedEarth) {
    body := .prim (.createToken .controller TCC.TCC_105.id 1) }]

/-- Bind an Earth Bond modifier to the actual card that received the payment. -/
def earthBondBuff (base : CardDef) (modifier : ContinuousMod) : CardDef :=
  WTR.draftCard base [.static_ (some pitchedEarth) .self_ modifier]

/-- Seeds of Strength produces one additional Might when an Earth card pays for this layer. -/
def seedsOfStrength (base : CardDef) (count : Nat) : CardDef :=
  let create (amount : Nat) := Effect.prim (.createToken .controller TCC.TCC_105.id amount)
  WTR.draftCard base [] (some { body := .ifThen pitchedEarth (create (count + 1)) (create count) })

/-- Bracken Rap, red. -/
def TER_008_R : CardDef := { brackenRap TER_008_R_meta with status := .full }
/-- Bracken Rap, yellow. -/
def TER_014_Y : CardDef := { brackenRap TER_014_Y_meta with status := .full }
/-- Log Fall, red. -/
def TER_011_R : CardDef := { earthBondBuff TER_011_R_meta (.grantKeyword .overpower) with status := .full }
/-- Log Fall, yellow. -/
def TER_015_Y : CardDef := { earthBondBuff TER_015_Y_meta (.grantKeyword .overpower) with status := .full }
/-- Strong Wood, red. -/
def TER_012_R : CardDef := { earthBondBuff TER_012_R_meta (.addPower (.const 1)) with status := .full }
/-- Strong Wood, yellow. -/
def TER_016_Y : CardDef := { earthBondBuff TER_016_Y_meta (.addPower (.const 1)) with status := .full }
/-- Seeds of Strength, yellow. -/
def TER_018_Y : CardDef := { seedsOfStrength TER_018_Y_meta 2 with status := .full }
/-- Seeds of Strength, blue. -/
def TER_025_B : CardDef := { seedsOfStrength TER_025_B_meta 1 with status := .full }

/-- Young Aurora. -/
def AUR_001 : CardDef := { ELE.auroraLightning AUR_001_meta with status := .full }

/-- Aether Crackers can be sacrificed after a controlled attack hits a hero. -/
def AUR_005 : CardDef :=
  let ping := Effect.prim (.dealDamage .arcane .defendingHero (.const 1))
  { WTR.draftCard AUR_005_meta [.triggered .onControlledAttackHitsHero false none none {
      body := .may (.destroyThen .self_ ping) .nop }] with status := .full }

/-- Lightning Flow is enabled by paying to play a Lightning card this turn. -/
def lightningFlow : Condition := .playedSupertypeThisTurn (.talent .lightning)

/-- Apply a Lightning-dependent live modifier while the card is attacking. -/
def lightningFlowAttack (base : CardDef) (modifier : ContinuousMod) : CardDef :=
  WTR.draftCard base [.static_ (some lightningFlow) .self_ modifier]

/-- Crackling, red. -/
def AUR_007_R : CardDef := { lightningFlowAttack AUR_007_R_meta (.addPower (.const 1)) with status := .full }

/-- Crackling, yellow. -/
def AUR_015_Y : CardDef := { lightningFlowAttack AUR_015_Y_meta (.addPower (.const 1)) with status := .full }

/-- Photon Rush, red. -/
def AUR_011_R : CardDef := { lightningFlowAttack AUR_011_R_meta (.grantKeyword .goAgain) with status := .full }

/-- Photon Rush, blue. -/
def AUR_024_B : CardDef := { lightningFlowAttack AUR_024_B_meta (.grantKeyword .goAgain) with status := .full }

/-- Static Shock checks Lightning Flow when its hit trigger resolves. -/
def staticShock (base : CardDef) : CardDef :=
  WTR.draftCard base [.triggered .onHitHero false none none {
    body := .ifThen lightningFlow (.prim (.dealDamage .arcane .defendingHero (.const 1))) .nop }]

/-- Static Shock, red. -/
def AUR_012_R : CardDef := { staticShock AUR_012_R_meta with status := .full }

/-- Static Shock, yellow. -/
def AUR_019_Y : CardDef := { staticShock AUR_019_Y_meta with status := .full }

/-- Harness Lightning always declares a hero, then checks Lightning Flow on resolution. -/
def harnessLightning (base : CardDef) (amount : Nat) : CardDef :=
  let bolt := Effect.prim (.dealDamage .arcane (.ownerOfSlot 0) (.const (Int.ofNat amount)))
  WTR.draftCard base [] (some {
    targets := [{ kind := .hero }], body := .ifThen lightningFlow bolt .nop })

/-- Harness Lightning, red. -/
def AUR_013_R : CardDef := { harnessLightning AUR_013_R_meta 3 with status := .full }

/-- Harness Lightning, yellow. -/
def AUR_020_Y : CardDef := { harnessLightning AUR_020_Y_meta 2 with status := .full }

/-- Spark Spray can pay for additional power after a defender appears. -/
def sparkSpray (base : CardDef) : CardDef :=
  WTR.draftCard base [.triggered (.onDefendedThreshold 1) false none none {
    body := .mayPayResources .controller 1 (.grant .self_ (.addPower (.const 1)) .thisChainLink) }]

/-- Spark Spray, yellow. -/
def AUR_022_Y : CardDef := { sparkSpray AUR_022_Y_meta with status := .full }

/-- Spark Spray, blue. -/
def AUR_025_B : CardDef := { sparkSpray AUR_025_B_meta with status := .full }

/-- Terra can pay for Might in each end phase while an Earth card is pitched. -/
def TER_001 : CardDef :=
  let earth : CardFilter := { supertypes := [.talent .earth] }
  { WTR.draftCard TER_001_meta [.triggered .onEachEndPhase false none
      (some (.zoneCountGe .controller .pitch earth 1)) {
        body := .mayPayResources .controller 1 (.prim (.createToken .controller TCC.TCC_105.id 1)) }]
    with status := .full }

/-- Hard Knuckle can be sacrificed for power on the exact attack action card just played. -/
def TER_006 : CardDef :=
  let power := Effect.grant .playedCard (.addPower (.const 1)) .thisChainLink
  { WTR.draftCard TER_006_meta [.triggered (.onPlayCard .attackAction) false none none {
      body := .may (.destroyThen .self_ power) .nop }] with status := .full }

/-- Star Fall's attack benefits immediately when its controller plays a Lightning card. -/
def AUR_002 : CardDef :=
  { WTR.draftCard AUR_002_meta [
      WTR.weaponAttackAbility 1,
      .static_ (some lightningFlow) .sourceWeaponAttacks (.addPower (.const 1)),
      .static_ (some lightningFlow) .sourceWeaponAttacks (.grantKeyword .goAgain) ] with status := .full }

/-- Redwood Hammer's attack uses the Earth cards pitched to pay for that attack. -/
def TER_002 : CardDef :=
  { WTR.draftCard TER_002_meta [
      WTR.weaponAttackAbility 3,
      .static_ (some pitchedEarth) .sourceWeaponAttacks (.addPower (.const 1)) ] with status := .full }

/-- Create a turn-wide attack-gain replacement and preserve the card's printed keywords. -/
def amplifyAttackGain (base : CardDef) (extra : Nat) (once : Bool) : CardDef :=
  let replacement := ContinuousMod.improveAttackPowerGain extra once
  WTR.draftCard base [] (some { body := .grant (.player .controller) replacement .thisTurn })

/-- Flourish, yellow. -/
def TER_017_Y : CardDef := { amplifyAttackGain TER_017_Y_meta 3 true with status := .partial }

/-- Every positive attack-power gain this turn gets one extra power. -/
def TER_019_Y : CardDef := { amplifyAttackGain TER_019_Y_meta 1 false with status := .partial }

/-- Flourish, blue. -/
def TER_024_B : CardDef := { amplifyAttackGain TER_024_B_meta 2 true with status := .partial }

/-- Card definitions with native behavior in the simulation database. -/
def overrides : List CardDef := [
  AUR_002, TER_002, TER_017_Y, TER_019_Y, TER_024_B,
  AUR_005, AUR_007_R, AUR_015_Y, AUR_011_R, AUR_024_B, AUR_012_R, AUR_019_Y,
  AUR_013_R, AUR_020_Y, AUR_022_Y, AUR_025_B, TER_001, TER_006,
  AUR_001,
  TER_008_R, TER_014_Y, TER_011_R, TER_015_Y, TER_012_R, TER_016_Y, TER_018_Y, TER_025_B,AUR_008_R, AUR_014_R, AUR_016_Y, AUR_021_Y, AUR_023_Y, TER_020_Y, TER_026_B, TER_027_B]

/-- Logical cards first printed in the two 1st Strike decks. -/
def firstStrikeCards : List CardDef :=
  Meta.allMeta.map fun base => (overrides.find? (fun card => card.id == base.id)).getD base

end FabCards.FST

end

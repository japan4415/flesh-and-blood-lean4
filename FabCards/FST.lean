module

public import FabCards.FST.Meta
public import FabCards.WTR
public import FabCards.TCC
public import FabCards.ELE

@[expose] public section

namespace FabCards.FST

open Fab FabCards.FST.Meta

/-- Aurora can create an Embodiment of Lightning after playing a Lightning card (CR 5.2.2). -/
def AUR_001 : CardDef := { WTR.draftCard AUR_001_meta [
    .activated .instant true { resources := 2 } [] (some (.playedSupertypeThisTurn (.talent .lightning)))
      false { body := .prim (.createToken .controller ELE.ELE_110.id 1) } ] with status := .full }

/-- Star Fall's attacks gain power and Go Again from the controller's Lightning plays (CR 1.4.3a). -/
def AUR_002 : CardDef :=
  let lightning := some (Condition.playedSupertypeThisTurn (.talent .lightning))
  { WTR.draftCard AUR_002_meta [
      .activated .action true { actionPoints := 1, resources := 1 } [] none false {
        body := .prim .weaponAttack },
      .static_ lightning .self_ (.addPower (.const 1)),
      .static_ lightning .self_ (.grantKeyword .goAgain) ] with status := .full }

/-- Static Shock's Lightning Flow ability deals damage to the hero it hit (CR 7.5.4). -/
def AUR_012_R : CardDef := { WTR.draftCard AUR_012_R_meta [
    .triggered .onHitHero false none (some (.playedSupertypeThisTurn (.talent .lightning))) {
      body := .prim (.dealDamage .arcane .defendingHero (.const 1)) } ] with status := .full }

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

/-- Card definitions with native behavior in the simulation database. -/
def overrides : List CardDef := [
  AUR_001, AUR_002, AUR_012_R,
  TER_008_R, TER_014_Y, TER_011_R, TER_015_Y, TER_012_R, TER_016_Y, TER_018_Y, TER_025_B,AUR_008_R, AUR_014_R, AUR_016_Y, AUR_021_Y, AUR_023_Y, TER_020_Y, TER_026_B, TER_027_B]

/-- Logical cards first printed in the two 1st Strike decks. -/
def firstStrikeCards : List CardDef :=
  Meta.allMeta.map fun base => (overrides.find? (fun card => card.id == base.id)).getD base

end FabCards.FST

end

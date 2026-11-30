module

public import FabCards.FST.Meta
public import FabCards.WTR
public import FabCards.TCC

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

/-- Card definitions with native behavior in the simulation database. -/
def overrides : List CardDef := [AUR_008_R, AUR_014_R, AUR_016_Y, AUR_021_Y, AUR_023_Y, TER_020_Y, TER_026_B, TER_027_B]

/-- Logical cards first printed in the two 1st Strike decks. -/
def firstStrikeCards : List CardDef :=
  Meta.allMeta.map fun base => (overrides.find? (fun card => card.id == base.id)).getD base

end FabCards.FST

end

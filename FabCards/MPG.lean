module

public import FabCards.MPG.Meta
public import FabCards.HVY

@[expose] public section

namespace FabCards.MPG

open Fab FabCards.MPG.Meta

/-- Seismic Eruption creates three Seismic Surges at instant speed. -/
def MPG_024_Y : CardDef := { WTR.draftCard MPG_024_Y_meta [] (some {
  body := .prim (.createToken .controller WTR.WTR_075.id 3) }) with status := .full }

/-- Test of Iron Grip makes the losing hero discard after a decided Clash. -/
def MPG_025_R : CardDef :=
  { HVY.defendAndClash MPG_025_R_meta .loserDiscards with status := .full }

/-- Only a Guardian attack triggers Clash of Mountains. -/
def clashOfMountains (base : CardDef) : CardDef :=
  HVY.defendAndClash base (.winnerToken WTR.WTR_075.id) (.onDefendAttack (.attackSupertype (.class_ .guardian)))

/-- Clash of Mountains, red. -/
def MPG_061_R : CardDef := { clashOfMountains MPG_061_R_meta with status := .full }

/-- Clash of Mountains, yellow. -/
def MPG_062_Y : CardDef := { clashOfMountains MPG_062_Y_meta with status := .full }

/-- Clash of Mountains, blue. -/
def MPG_063_B : CardDef := { clashOfMountains MPG_063_B_meta with status := .full }

/-- Hostile Encroachment gives the attacked hero a draw and a discard on Crush. -/
def MPG_033_R : CardDef := { WTR.draftCard MPG_033_R_meta [
    .triggered .onAttackHero false none none { body := .prim (.draw .defendingHero (.const 1)) },
    .triggered .onCrush false none none { body := .prim (.discardChoice .defendingHero .any (.const 1)) }]
  with status := .full }

/-- Logical cards introduced with Mastery Pack Guardian and Smash Palace. -/
def mpgCards : List CardDef :=
  let overrides := [MPG_033_R, MPG_024_Y, MPG_025_R, MPG_061_R, MPG_062_Y, MPG_063_B]
  Meta.allMeta.map fun base => (overrides.find? (fun card => card.id == base.id)).getD base

end FabCards.MPG

end

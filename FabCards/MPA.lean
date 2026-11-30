module

public import FabCards.MPA.Meta
public import FabCards.WTR
public import FabCards.OUT.Meta

@[expose] public section

namespace FabCards.MPA

open Fab FabCards.MPA.Meta

/-- Apply the printed power or Go Again modifier while the corresponding hero is infected. -/
def infectionModifier (base : CardDef) (condition : Condition) (modifier : ContinuousMod) : CardDef :=
  WTR.draftCard base [.static_ (some condition) .self_ modifier]

/-- Generate Bloodrot Pox under the controller of this attack. -/
def hotZone (base : CardDef) : CardDef :=
  WTR.draftCard base [.triggered .onAttack false none none {
      body := .prim (.createToken .controller ⟨"OUT_234"⟩ 1) }]

/-- Feverish Strike, red. -/
def MPA_036_R : CardDef :=
  { infectionModifier MPA_036_R_meta .controllerInfected (.addPower (.const 1)) with status := .full }

/-- Feverish Strike, yellow. -/
def MPA_037_Y : CardDef :=
  { infectionModifier MPA_037_Y_meta .controllerInfected (.addPower (.const 1)) with status := .full }

/-- Feverish Strike, blue. -/
def MPA_038_B : CardDef :=
  { infectionModifier MPA_038_B_meta .controllerInfected (.addPower (.const 1)) with status := .full }

/-- Lab Rat, red. -/
def MPA_040_R : CardDef :=
  { infectionModifier MPA_040_R_meta .activeDefenderInfected (.addPower (.const 1)) with status := .full }

/-- Lab Rat, yellow. -/
def MPA_041_Y : CardDef :=
  { infectionModifier MPA_041_Y_meta .activeDefenderInfected (.addPower (.const 1)) with status := .full }

/-- Lab Rat, blue. -/
def MPA_042_B : CardDef :=
  { infectionModifier MPA_042_B_meta .activeDefenderInfected (.addPower (.const 1)) with status := .full }

/-- Desperate Drive, red. -/
def MPA_073_R : CardDef :=
  { infectionModifier MPA_073_R_meta .controllerInfected (.grantKeyword .goAgain) with status := .full }

/-- Desperate Drive, yellow. -/
def MPA_074_Y : CardDef :=
  { infectionModifier MPA_074_Y_meta .controllerInfected (.grantKeyword .goAgain) with status := .full }

/-- Desperate Drive, blue. -/
def MPA_075_B : CardDef :=
  { infectionModifier MPA_075_B_meta .controllerInfected (.grantKeyword .goAgain) with status := .full }

/-- Escaped Subject, red. -/
def MPA_076_R : CardDef :=
  { infectionModifier MPA_076_R_meta .activeDefenderInfected (.grantKeyword .goAgain) with status := .full }

/-- Escaped Subject, yellow. -/
def MPA_077_Y : CardDef :=
  { infectionModifier MPA_077_Y_meta .activeDefenderInfected (.grantKeyword .goAgain) with status := .full }

/-- Escaped Subject, blue. -/
def MPA_078_B : CardDef :=
  { infectionModifier MPA_078_B_meta .activeDefenderInfected (.grantKeyword .goAgain) with status := .full }

/-- In the Hot Zone, red. -/
def MPA_082_R : CardDef :=
  { hotZone MPA_082_R_meta with status := .full }

/-- In the Hot Zone, yellow. -/
def MPA_083_Y : CardDef :=
  { hotZone MPA_083_Y_meta with status := .full }

/-- In the Hot Zone, blue. -/
def MPA_084_B : CardDef :=
  { hotZone MPA_084_B_meta with status := .full }

/-- Viral Diffusion gives the attacking hero one of each Disease as it becomes a defender. -/
def AMO_019_R : CardDef :=
  let tokens := [OUT.Meta.OUT_235_meta.id, OUT.Meta.OUT_236_meta.id, OUT.Meta.OUT_234_meta.id]
  let effects := tokens.map fun token => Effect.prim (.createToken .attackingHero token 1)
  { WTR.draftCard AMO_019_R_meta [
    .triggered .onDefend false none none { body := .seqL effects }] with status := .full }

/-- Mastery Pack Assassin cards with native effects. -/
def overrides : List CardDef := [
  MPA_036_R, MPA_037_Y, MPA_038_B, MPA_040_R, MPA_041_Y, MPA_042_B,
  MPA_073_R, MPA_074_Y, MPA_075_B, MPA_076_R, MPA_077_Y, MPA_078_B,
  MPA_082_R, MPA_083_Y, MPA_084_B, AMO_019_R]

/-- Logical cards first printed in Mastery Pack Assassin and the Armory deck. -/
def mpaCards : List CardDef :=
  Meta.allMeta.map fun base => (overrides.find? (fun card => card.id == base.id)).getD base

end FabCards.MPA

end

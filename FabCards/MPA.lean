module

public import FabCards.MPA.Meta
public import FabCards.WTR
public import FabCards.OUT.Meta

@[expose] public section

namespace FabCards.MPA

open Fab FabCards.MPA.Meta

/-- Plague Mask protects its controller against Disease creation for the rest of the turn. -/
def AMO_003 : CardDef :=
  { WTR.draftCard AMO_003_meta [.activated .instant false {} [{ cost := .destroySelf }]
      none false { body := .grant (.player .controller) .cantCreateDiseaseTokens .thisTurn }]
    with status := .full }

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

/-- Send the infected defender's arsenal to the bottom of their deck. -/
def MPA_057_B : CardDef :=
  { WTR.draftCard MPA_057_B_meta [] (some {
      body := .ifThen .activeDefenderInfected
        (.prim (.putHeldCardsOnDeckBottom .defendingHero)) .nop }) with status := .full }

/-- Give the infected defender a resource payment that avoids the reaction's damage. -/
def MPA_058_B : CardDef :=
  { WTR.draftCard MPA_058_B_meta [] (some {
      body := .ifThen .activeDefenderInfected
        (.unlessPayResources .defendingHero 3 (.prim (.dealDamage .generic .defendingHero (.const 2)))) .nop })
    with status := .full }

/-- Weaken the infected defender's defending cards for the current attack. -/
def MPA_059_B : CardDef :=
  { WTR.draftCard MPA_059_B_meta [] (some {
      body := .ifThen .activeDefenderInfected
        (.grant .defendingCards (.addDefense (.const (-1))) .thisChainLink) .nop }) with status := .full }

/-- Viral Accelerant copies one of each Disease name to the defending hero. -/
def MPA_063_B : CardDef :=
  { WTR.draftCard MPA_063_B_meta [] (some {
      body := .prim (.createDistinctTokenCopies .controller .defendingHero .disease) }) with status := .full }

/-- If the attacker used an attack reaction, infect the hero hit by the attack. -/
def sneakingDisease (base : CardDef) (token : CardId) : CardDef :=
  WTR.draftCard base [.triggered .onHitHero false none (some .attackReactionUsedOnLink) {
    body := .prim (.createToken .defendingHero token 1) }]

/-- Sneaking Exhaustion gives the defender Inertia after a paid attack reaction. -/
def MPA_043_R : CardDef := { sneakingDisease MPA_043_R_meta OUT.Meta.OUT_236_meta.id with status := .full }

/-- Sneaking Rot gives the defender Bloodrot Pox after a paid attack reaction. -/
def MPA_044_R : CardDef := { sneakingDisease MPA_044_R_meta OUT.Meta.OUT_234_meta.id with status := .full }

/-- Sneaking Weakness gives the defender Frailty after a paid attack reaction. -/
def MPA_045_R : CardDef := { sneakingDisease MPA_045_R_meta OUT.Meta.OUT_235_meta.id with status := .full }

/-- A hit on an Assassin hero creates the specified Disease under that hero's control. -/
def spawnDisease (base : CardDef) (token : CardId) : CardDef :=
  WTR.draftCard base [.triggered .onHitHero false none (some (.activeDefenderSupertype (.class_ .assassin))) {
    body := .prim (.createToken .defendingHero token 1) }]

/-- Spawn Bloodrot. -/
def MPA_100_R : CardDef := { spawnDisease MPA_100_R_meta OUT.Meta.OUT_234_meta.id with status := .full }

/-- Spawn Frailty. -/
def MPA_101_R : CardDef := { spawnDisease MPA_101_R_meta OUT.Meta.OUT_235_meta.id with status := .full }

/-- Spawn Inertia. -/
def MPA_102_R : CardDef := { spawnDisease MPA_102_R_meta OUT.Meta.OUT_236_meta.id with status := .full }

/-- Gain one defense for the rest of the link when defending a Dagger. -/
def needlebane (base : CardDef) : CardDef :=
  WTR.draftCard base [.triggered .onDefend false none (some (.defendingAttackSubtype .dagger)) {
    body := .grant .self_ (.addDefense (.const 1)) .thisChainLink }]

/-- Needlebane Cowl. -/
def MPA_137 : CardDef := { needlebane MPA_137_meta with status := .full }

/-- Needlebane Coat. -/
def MPA_138 : CardDef := { needlebane MPA_138_meta with status := .full }

/-- Needlebane Gauntlets. -/
def MPA_139 : CardDef := { needlebane MPA_139_meta with status := .full }

/-- Needlebane Steppers. -/
def MPA_140 : CardDef := { needlebane MPA_140_meta with status := .full }

/-- Viral Diffusion gives the attacking hero one of each Disease as it becomes a defender. -/
def AMO_019_R : CardDef :=
  let tokens := [OUT.Meta.OUT_235_meta.id, OUT.Meta.OUT_236_meta.id, OUT.Meta.OUT_234_meta.id]
  let effects := tokens.map fun token => Effect.prim (.createToken .attackingHero token 1)
  { WTR.draftCard AMO_019_R_meta [
    .triggered .onDefend false none none { body := .seqL effects }] with status := .full }

/-- Mastery Pack Assassin cards with native effects. -/
def overrides : List CardDef := [
  AMO_003,
  MPA_036_R, MPA_037_Y, MPA_038_B, MPA_040_R, MPA_041_Y, MPA_042_B,
  MPA_073_R, MPA_074_Y, MPA_075_B, MPA_076_R, MPA_077_Y, MPA_078_B,
  MPA_043_R, MPA_044_R, MPA_045_R, MPA_057_B, MPA_058_B, MPA_059_B, MPA_063_B,
  MPA_082_R, MPA_083_Y, MPA_084_B, MPA_100_R, MPA_101_R, MPA_102_R,
  MPA_137, MPA_138, MPA_139, MPA_140, AMO_019_R]

/-- Logical cards first printed in Mastery Pack Assassin and the Armory deck. -/
def mpaCards : List CardDef :=
  Meta.allMeta.map fun base => (overrides.find? (fun card => card.id == base.id)).getD base

end FabCards.MPA

end

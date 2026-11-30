module

public import FabCards.SEA.Meta
public import FabCards.ARC
public import FabCards.DYN

@[expose] public section

namespace FabCards.SEA

open Fab FabCards.SEA.Meta

/-- A Harpoon arrow with no additional printed effects. -/
def SEA_092_B : CardDef := { SEA_092_B_meta with status := .full }

/-- Monkey Powder prepares one arrow attack before drawing a card. -/
def SEA_102_R : CardDef :=
  let arrow : CardFilter := { subtypes := [.arrow] }
  { WTR.draftCard SEA_102_R_meta [] (some { body := .seqL [
        .grant (.nextAttack arrow) (.addPower (.const 1)) .thisTurn,
        .grant (.nextAttack arrow) (.grantKeyword .overpower) .thisTurn,
        .prim (.draw .controller (.const 1)) ] }) with status := .full }

/-- Dry Powder Shot uses the face-up arsenal entry trigger. -/
def SEA_106_R : CardDef := { ARC.headShot SEA_106_R_meta with status := .full }

/-- Swift Shot gets Go Again for the turn when it enters arsenal face up. -/
def SEA_110_R : CardDef := { WTR.draftCard SEA_110_R_meta [
    .triggered .onArsenalFaceUp false none none {
      body := .grant .self_ (.grantKeyword .goAgain) .thisTurn } ] with status := .full }

/-- Pirate equipment with a destruction cost and Go Again at action speed. -/
def pirateEquipmentAction (base : CardDef) (resources : Nat) (body : Effect) : CardDef :=
  WTR.draftCard base [.activated .action false { actionPoints := 1, resources }
      [{ cost := .destroySelf }] none true { body }]

/-- Blue Sea Tricorn can be spent to draw one card. -/
def SEA_126 : CardDef :=
  { pirateEquipmentAction SEA_126_meta 3 (.prim (.draw .controller (.const 1))) with status := .full }

/-- Buccaneer's Bounty can be spent to gain a resource. -/
def SEA_127 : CardDef :=
  { pirateEquipmentAction SEA_127_meta 0 (.prim (.gainResource .controller (.const 1))) with status := .full }

/-- Fish Fingers increases the power of the next attack. -/
def SEA_128 : CardDef :=
  { pirateEquipmentAction SEA_128_meta 1
      (.grant (.nextAttack {}) (.addPower (.const 1)) .thisTurn) with status := .full }

/-- Peg Leg grants Go Again to the next attack. -/
def SEA_129 : CardDef :=
  { pirateEquipmentAction SEA_129_meta 3
      (.grant (.nextAttack {}) (.grantKeyword .goAgain) .thisTurn) with status := .full }

/-- Materialize a High Tide modifier while two blue cards are in the pitch zone. -/
def highTide (base : CardDef) (modifier : ContinuousMod) : CardDef :=
  let blue : CardFilter := { color := some .blue }
  WTR.draftCard base [.static_ (some (.zoneCountGe .controller .pitch blue 2)) .self_ modifier]

/-- Battalion Barque, red. -/
def SEA_152_R : CardDef := { highTide SEA_152_R_meta (.addPower (.const 2)) with status := .full }

/-- Battalion Barque, yellow. -/
def SEA_153_Y : CardDef := { highTide SEA_153_Y_meta (.addPower (.const 2)) with status := .full }

/-- Battalion Barque, blue. -/
def SEA_154_B : CardDef := { highTide SEA_154_B_meta (.addPower (.const 2)) with status := .full }

/-- Swiftwater Sloop, red. -/
def SEA_166_R : CardDef := { highTide SEA_166_R_meta (.grantKeyword .goAgain) with status := .full }

/-- Swiftwater Sloop, yellow. -/
def SEA_167_Y : CardDef := { highTide SEA_167_Y_meta (.grantKeyword .goAgain) with status := .full }

/-- Swiftwater Sloop, blue. -/
def SEA_168_B : CardDef := { highTide SEA_168_B_meta (.grantKeyword .goAgain) with status := .full }

/-- Strike Gold creates one Gold when it hits. -/
def strikeGold (base : CardDef) : CardDef :=
  WTR.draftCard base [.triggered .onHit false none none {
      body := .prim (.createToken .controller DYN.DYN_243.id 1) }]

/-- Strike Gold, red. -/
def SEA_229_R : CardDef := { strikeGold SEA_229_R_meta with status := .full }

/-- Strike Gold, yellow. -/
def SEA_230_Y : CardDef := { strikeGold SEA_230_Y_meta with status := .full }

/-- Strike Gold, blue. -/
def SEA_231_B : CardDef := { strikeGold SEA_231_B_meta with status := .full }

/-- Claw of Vynserakai is a one-resource dagger with Spellvoid. -/
def SEA_257 : CardDef := { WTR.draftCard SEA_257_meta [WTR.weaponAttackAbility 1] with status := .full }

/-- Redspine Manta taps to put a chosen arrow from hand into arsenal face up. -/
def SEA_094 : CardDef :=
  { WTR.draftCard SEA_094_meta [.activated .action false { actionPoints := 1 } [{ cost := .tapSource }]
      none true { body := .prim (.putRequiredHandArsenal .controller { subtypes := [.arrow] }) }]
    with status := .full }

/-- Load a chosen arrow and give it one power for this turn after paying the Fins' cost. -/
def SEA_097 : CardDef :=
  { WTR.draftCard SEA_097_meta [.activated .action false { resources := 1, actionPoints := 1 }
      [{ cost := .destroySelf }] none true {
        body := .prim (.putRequiredHandArsenal .controller { subtypes := [.arrow] } (some 1)) }]
    with status := .full }

/-- Old Knocker taps the hero and destroys itself to gain a resource. -/
def SEA_182 : CardDef :=
  { WTR.draftCard SEA_182_meta [.activated .instant false {} [{ cost := .tapHero }, { cost := .destroySelf }]
    none false { body := .prim (.gainResource .controller (.const 1)) }]
    with status := .full }

/-- Quartermaster's Boots grant Go Again to the next non-attack action card. -/
def SEA_185 : CardDef := { WTR.draftCard SEA_185_meta [
    .activated .action false { actionPoints := 1, resources := 2 } [{ cost := .destroySelf }] none true {
      body := .grant (.player .controller) .nextNonAttackActionGoAgain .thisTurn }]
  with status := .full }

/-- High Seas definitions with native effects. -/
def overrides : List CardDef := [SEA_185, SEA_094, SEA_097, SEA_182,
  SEA_092_B, SEA_102_R, SEA_106_R, SEA_110_R, SEA_126, SEA_127, SEA_128, SEA_129,
  SEA_152_R, SEA_153_Y, SEA_154_B, SEA_166_R, SEA_167_Y, SEA_168_B,
  SEA_229_R, SEA_230_Y, SEA_231_B, SEA_257]

/-- Logical cards first printed in High Seas or its launch Armory deck. -/
def seaCards : List CardDef :=
  Meta.allMeta.map fun base => (overrides.find? (fun card => card.id == base.id)).getD base

end FabCards.SEA

end

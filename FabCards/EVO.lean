module

public import FabCards.EVO.Meta
public import FabCards.WTR
public import FabCards.ARC
public import FabCards.DTD

@[expose] public section

namespace FabCards.EVO

open Fab FabCards.EVO.Meta

/-- Teklo Base Head uses Blade Break. -/
def EVO_018 : CardDef := { EVO_018_meta with status := .full }

/-- Teklo Base Chest uses Blade Break. -/
def EVO_019 : CardDef := { EVO_019_meta with status := .full }

/-- Teklo Base Arms uses Blade Break. -/
def EVO_020 : CardDef := { EVO_020_meta with status := .full }

/-- Teklo Base Legs uses Blade Break. -/
def EVO_021 : CardDef := { EVO_021_meta with status := .full }

/-- Offer Galvanize when the card defends. -/
def galvanizeBlock (base : CardDef) : CardDef :=
  WTR.draftCard base [.triggered .onDefend false none none {
    body := .prim (.galvanize (.defense 2)) }]

/-- Cognition Field, red. -/
def EVO_117_R : CardDef := { galvanizeBlock EVO_117_R_meta with status := .full }

/-- Cognition Field, yellow. -/
def EVO_118_Y : CardDef := { galvanizeBlock EVO_118_Y_meta with status := .full }

/-- Cognition Field, blue. -/
def EVO_119_B : CardDef := { galvanizeBlock EVO_119_B_meta with status := .full }

/-- Infuse Alloy, red. -/
def EVO_120_R : CardDef := { galvanizeBlock EVO_120_R_meta with status := .full }

/-- Infuse Alloy, yellow. -/
def EVO_121_Y : CardDef := { galvanizeBlock EVO_121_Y_meta with status := .full }

/-- Infuse Alloy, blue. -/
def EVO_122_B : CardDef := { galvanizeBlock EVO_122_B_meta with status := .full }

/-- Infuse Titanium, red. -/
def EVO_123_R : CardDef := { galvanizeBlock EVO_123_R_meta with status := .full }

/-- Infuse Titanium, yellow. -/
def EVO_124_Y : CardDef := { galvanizeBlock EVO_124_Y_meta with status := .full }

/-- Infuse Titanium, blue. -/
def EVO_125_B : CardDef := { galvanizeBlock EVO_125_B_meta with status := .full }

/-- Increase the next Mechanologist attack's power by the printed amount. -/
def gigawatt (base : CardDef) (bonus : Nat) : CardDef :=
  let filter : CardFilter := { supertypes := [.class_ .mechanologist] }
  WTR.draftCard base [] (some { body := .grant (.nextAttack filter) (.addPower (.const bonus)) .thisTurn })

/-- Gigawatt, red. -/
def EVO_156_R : CardDef := { gigawatt EVO_156_R_meta 4 with status := .full }

/-- Gigawatt, yellow. -/
def EVO_157_Y : CardDef := { gigawatt EVO_157_Y_meta 3 with status := .full }

/-- Gigawatt, blue. -/
def EVO_158_B : CardDef := { gigawatt EVO_158_B_meta 2 with status := .full }

/-- Zero to Fifty, red, uses Boost. -/
def EVO_162_R : CardDef := { EVO_162_R_meta with status := .full }

/-- Zero to Fifty, yellow, uses Boost. -/
def EVO_163_Y : CardDef := { EVO_163_Y_meta with status := .full }

/-- Zero to Fifty, blue, uses Boost. -/
def EVO_164_B : CardDef := { EVO_164_B_meta with status := .full }

/-- Razzle Dazzle, red, uses Boost. -/
def EVO_165_R : CardDef := { EVO_165_R_meta with status := .full }

/-- Razzle Dazzle, yellow, uses Boost. -/
def EVO_166_Y : CardDef := { EVO_166_Y_meta with status := .full }

/-- Razzle Dazzle, blue, uses Boost. -/
def EVO_167_B : CardDef := { EVO_167_B_meta with status := .full }

/-- Full Tilt, red, uses Boost. -/
def EVO_168_R : CardDef := { EVO_168_R_meta with status := .full }

/-- Full Tilt, yellow, uses Boost. -/
def EVO_169_Y : CardDef := { EVO_169_Y_meta with status := .full }

/-- Full Tilt, blue, uses Boost. -/
def EVO_170_B : CardDef := { EVO_170_B_meta with status := .full }

/-- Gas Guzzler, red, uses Boost. -/
def EVO_171_R : CardDef := { EVO_171_R_meta with status := .full }

/-- Gas Guzzler, yellow, uses Boost. -/
def EVO_172_Y : CardDef := { EVO_172_Y_meta with status := .full }

/-- Gas Guzzler, blue, uses Boost. -/
def EVO_173_B : CardDef := { EVO_173_B_meta with status := .full }

/-- Opt once when the Boost attack hits. -/
def optOnHit (base : CardDef) : CardDef :=
  WTR.draftCard base [.triggered .onHit false none none { body := .prim (.opt .controller 1) }]

/-- Data Link, red. -/
def EVO_186_R : CardDef := { optOnHit EVO_186_R_meta with status := .full }

/-- Data Link, yellow. -/
def EVO_187_Y : CardDef := { optOnHit EVO_187_Y_meta with status := .full }

/-- Data Link, blue. -/
def EVO_188_B : CardDef := { optOnHit EVO_188_B_meta with status := .full }

/-- Dive Through Data, red. -/
def EVO_189_R : CardDef := { optOnHit EVO_189_R_meta with status := .full }

/-- Dive Through Data, yellow. -/
def EVO_190_Y : CardDef := { optOnHit EVO_190_Y_meta with status := .full }

/-- Dive Through Data, blue. -/
def EVO_191_B : CardDef := { optOnHit EVO_191_B_meta with status := .full }

/-- On a hit, offer to deploy an eligible item from the controller's hand. -/
def deployOnHit (base : CardDef) : CardDef :=
  WTR.draftCard base [.triggered .onHit false none none {
    body := .prim (.putHandPermanent .controller { subtypes := [.item], maxCost := some 1 }) }]

/-- Expedite, red. -/
def EVO_198_R : CardDef := { deployOnHit EVO_198_R_meta with status := .full }

/-- Expedite, yellow. -/
def EVO_199_Y : CardDef := { deployOnHit EVO_199_Y_meta with status := .full }

/-- Expedite, blue. -/
def EVO_200_B : CardDef := { deployOnHit EVO_200_B_meta with status := .full }

/-- MetEx, red. -/
def EVO_201_R : CardDef := { deployOnHit EVO_201_R_meta with status := .full }

/-- MetEx, yellow. -/
def EVO_202_Y : CardDef := { deployOnHit EVO_202_Y_meta with status := .full }

/-- MetEx, blue. -/
def EVO_203_B : CardDef := { deployOnHit EVO_203_B_meta with status := .full }

/-- Under Loop, yellow. -/
def EVO_217_Y : CardDef := { ARC.overLoop EVO_217_Y_meta with status := .full }

/-- Under Loop, blue. -/
def EVO_218_B : CardDef := { ARC.overLoop EVO_218_B_meta with status := .full }

/-- The hero hit by Intoxicating Shot creates both tokens. -/
def EVO_241_B : CardDef := { WTR.draftCard EVO_241_B_meta [.triggered .onHitHero false none none {
    body := .seqL [
      .prim (.createToken .defendingHero DTD.DTD_232.id 1),
      .prim (.createToken .defendingHero WTR.WTR_225.id 1) ] }] with status := .full }

/-- Card definitions with native behavior in the simulation database. -/
def overrides : List CardDef := [
  EVO_018, EVO_019, EVO_020, EVO_021,
  EVO_117_R, EVO_118_Y, EVO_119_B, EVO_120_R, EVO_121_Y, EVO_122_B,
  EVO_123_R, EVO_124_Y, EVO_125_B, EVO_156_R, EVO_157_Y,
  EVO_158_B, EVO_162_R, EVO_163_Y, EVO_164_B, EVO_165_R, EVO_166_Y,
  EVO_167_B, EVO_168_R, EVO_169_Y, EVO_170_B, EVO_171_R, EVO_172_Y,
  EVO_173_B, EVO_186_R, EVO_187_Y, EVO_188_B, EVO_189_R, EVO_190_Y,
  EVO_191_B, EVO_198_R, EVO_199_Y, EVO_200_B, EVO_201_R, EVO_202_Y,
  EVO_203_B, EVO_217_Y, EVO_218_B, EVO_241_B]

/-- Logical cards first printed in the Bright Lights booster. -/
def evoCards : List CardDef :=
  Meta.allMeta.map fun base => (overrides.find? (fun card => card.id == base.id)).getD base

end FabCards.EVO

end

module

public import FabCards.OMN.Meta
public import FabCards.ARC
public import FabCards.DYN
public import FabCards.ELE
public import FabCards.HVY

@[expose] public section

namespace FabCards.OMN

open Fab FabCards.OMN.Meta

/-- Flash Bolt, red. -/
def OMN_106_R : CardDef := { ARC.arcaneAtHero OMN_106_R_meta 3 with status := .full }

/-- Flash Bolt, yellow. -/
def OMN_107_Y : CardDef := { ARC.arcaneAtHero OMN_107_Y_meta 2 with status := .full }

/-- Flash Bolt, blue. -/
def OMN_108_B : CardDef := { ARC.arcaneAtHero OMN_108_B_meta 1 with status := .full }

/-- Tome of Quandaries creates two Ponders. -/
def OMN_133_B : CardDef := { WTR.draftCard OMN_133_B_meta [] (some {
  body := .prim (.createToken .controller DYN.DYN_244.id 2) }) with status := .full }

/-- Cosmic Flare provides three resources. -/
def OMN_187_R : CardDef := { WTR.draftCard OMN_187_R_meta [] (some {
  body := .prim (.gainResource .controller (.const 3)) }) with status := .full }

/-- Starworld Warning creates two Lightning Flow tokens. -/
def OMN_188_Y : CardDef := { WTR.draftCard OMN_188_Y_meta [] (some {
  body := .prim (.createToken .controller OMN_203_meta.id 2) }) with status := .full }

/-- Starlight Road lets the controller choose the token to create. -/
def OMN_189_B : CardDef := { WTR.draftCard OMN_189_B_meta [] (some {
  body := .chooseOneL [.prim (.createToken .controller ELE.ELE_110.id 1),
    .prim (.createToken .controller OMN_203_meta.id 1)] }) with status := .full }

/-- Lightning Flow has no printed abilities. -/
def OMN_203 : CardDef := { OMN_203_meta with status := .full }

/-- Electrolyze, red. -/
def OMN_163_R : CardDef := { OMN_163_R_meta with status := .full }

/-- Electrolyze, yellow. -/
def OMN_164_Y : CardDef := { OMN_164_Y_meta with status := .full }

/-- Electrolyze, blue. -/
def OMN_165_B : CardDef := { OMN_165_B_meta with status := .full }

/-- Tap the hero and destroy this equipment to create a one-point shield. -/
def sanctuaryArmor (base : CardDef) : CardDef :=
  WTR.draftCard base [.activated .instant false {} [{ cost := .tapHero }, { cost := .destroySelf }]
    none false { body := .prim (.preventDamageOnce .controller (.const 1)) }]

/-- Helm of Astral Sanctuary. -/
def OMN_209 : CardDef := { sanctuaryArmor OMN_209_meta with status := .full }

/-- Robe of Astral Sanctuary. -/
def OMN_210 : CardDef := { sanctuaryArmor OMN_210_meta with status := .full }

/-- Gloves of Astral Sanctuary. -/
def OMN_211 : CardDef := { sanctuaryArmor OMN_211_meta with status := .full }

/-- Boots of Astral Sanctuary. -/
def OMN_212 : CardDef := { sanctuaryArmor OMN_212_meta with status := .full }

/-- Tap to attack and optionally wager Gold on Pile Driver's hit. -/
def OMN_230 : CardDef :=
  { WTR.draftCard OMN_230_meta [
      .activated .action false { actionPoints := 1, resources := 4 } [{ cost := .tapSource }]
        none false { body := .prim .weaponAttack },
      .triggered .onAttack false none none { body := HVY.optionalWager (.tokens [DYN.DYN_243.id]) }]
    with status := .full }

/-- Logical cards first printed in Omens of the Third Age. -/
def omnCards : List CardDef :=
  let overrides := [OMN_163_R, OMN_164_Y, OMN_165_B, OMN_106_R, OMN_107_Y, OMN_108_B, OMN_133_B, OMN_187_R, OMN_188_Y, OMN_189_B, OMN_203, OMN_209, OMN_210, OMN_211, OMN_212, OMN_230]
  Meta.allMeta.map fun base => (overrides.find? (fun card => card.id == base.id)).getD base

end FabCards.OMN

end

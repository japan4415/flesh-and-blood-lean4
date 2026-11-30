module

public import FabCards.UPR.Meta

@[expose] public section

namespace FabCards.UPR

open Fab FabCards.UPR.Meta

/-- Red Dust Runner Outlaw. -/
def UPR_066_R : CardDef := { UPR_066_R_meta with status := .full }

/-- Yellow Dust Runner Outlaw. -/
def UPR_067_Y : CardDef := { UPR_067_Y_meta with status := .full }

/-- Blue Dust Runner Outlaw. -/
def UPR_068_B : CardDef := { UPR_068_B_meta with status := .full }

/-- Red Rebellious Rush. -/
def UPR_072_R : CardDef := { UPR_072_R_meta with status := .full }

/-- Yellow Rebellious Rush. -/
def UPR_073_Y : CardDef := { UPR_073_Y_meta with status := .full }

/-- Blue Rebellious Rush. -/
def UPR_074_B : CardDef := { UPR_074_B_meta with status := .full }

/-- Red Ronin Renegade. -/
def UPR_078_R : CardDef := { UPR_078_R_meta with status := .full }

/-- Yellow Ronin Renegade. -/
def UPR_079_Y : CardDef := { UPR_079_Y_meta with status := .full }

/-- Blue Ronin Renegade. -/
def UPR_080_B : CardDef := { UPR_080_B_meta with status := .full }

/-- Red Critical Strike. -/
def UPR_206_R : CardDef := { UPR_206_R_meta with status := .full }

/-- Yellow Critical Strike. -/
def UPR_207_Y : CardDef := { UPR_207_Y_meta with status := .full }

/-- Blue Critical Strike. -/
def UPR_208_B : CardDef := { UPR_208_B_meta with status := .full }

/-- Quelling Robe uses the standard paid Quell prevention. -/
def UPR_184 : CardDef := { UPR_184_meta with status := .full }

/-- Quelling Sleeves use the standard paid Quell prevention. -/
def UPR_185 : CardDef := { UPR_185_meta with status := .full }

/-- Quelling Slippers use the standard paid Quell prevention. -/
def UPR_186 : CardDef := { UPR_186_meta with status := .full }

/-- Set the life gain for a printed Healing Balm. -/
def healingBalm (base : CardDef) (amount : Nat) : CardDef :=
  let effect : EffectDef := { body := .prim (.gainLife .controller (.const amount)) }
  { base with front := { base.front with playEffect := some effect } }

/-- Healing Balm, red. -/
def UPR_215_R : CardDef := { healingBalm UPR_215_R_meta 3 with status := .full }

/-- Healing Balm, yellow. -/
def UPR_216_Y : CardDef := { healingBalm UPR_216_Y_meta 2 with status := .full }

/-- Healing Balm, blue. -/
def UPR_217_B : CardDef := { healingBalm UPR_217_B_meta 1 with status := .full }

/-- Card definitions with behavior available in the simulation database. -/
def overrides : List CardDef :=
  [UPR_066_R, UPR_067_Y, UPR_068_B,
   UPR_072_R, UPR_073_Y, UPR_074_B,
   UPR_078_R, UPR_079_Y, UPR_080_B,
   UPR_184, UPR_185, UPR_186,
   UPR_206_R, UPR_207_Y, UPR_208_B, UPR_215_R, UPR_216_Y, UPR_217_B]

/-- Logical cards introduced in Uprising or its launch decks. -/
def uprCards : List CardDef :=
  Meta.allMeta.map fun base => (overrides.find? (fun card => card.id == base.id)).getD base

end FabCards.UPR

end

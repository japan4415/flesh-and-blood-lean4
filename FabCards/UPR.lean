module

public import FabCards.UPR.Meta
public import FabCards.WTR
public import FabCards.ELE.Meta

@[expose] public section

namespace FabCards.UPR

open Fab FabCards.UPR.Meta

/-- Aether Ashwing uses the standard Arcane Barrier offered to its controller. -/
def UPR_042 : CardDef := { UPR_042_meta with status := .full }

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

/-- Give a printed spell its base arcane damage and living-card target. -/
def arcaneToLiving (base : CardDef) (amount : Nat) : CardDef :=
  let effect : EffectDef :=
    { targets := [{ kind := .livingCard }]
      body := .prim (.dealDamageToLiving .arcane (.slot 0) (.const amount)) }
  { base with front := { base.front with playEffect := some effect } }

/-- Aether Hail, red. -/
def UPR_127_R : CardDef := { arcaneToLiving UPR_127_R_meta 4 with status := .full }

/-- Aether Hail, yellow. -/
def UPR_128_Y : CardDef := { arcaneToLiving UPR_128_Y_meta 3 with status := .full }

/-- Aether Hail, blue. -/
def UPR_129_B : CardDef := { arcaneToLiving UPR_129_B_meta 2 with status := .full }

/-- Frosting, red. -/
def UPR_130_R : CardDef := { arcaneToLiving UPR_130_R_meta 3 with status := .full }

/-- Frosting, yellow. -/
def UPR_131_Y : CardDef := { arcaneToLiving UPR_131_Y_meta 2 with status := .full }

/-- Frosting, blue. -/
def UPR_132_B : CardDef := { arcaneToLiving UPR_132_B_meta 1 with status := .full }

/-- Ice Bolt, red. -/
def UPR_133_R : CardDef := { arcaneToLiving UPR_133_R_meta 5 with status := .full }

/-- Ice Bolt, yellow. -/
def UPR_134_Y : CardDef := { arcaneToLiving UPR_134_Y_meta 4 with status := .full }

/-- Ice Bolt, blue. -/
def UPR_135_B : CardDef := { arcaneToLiving UPR_135_B_meta 3 with status := .full }

/-- Aether Dart, red. -/
def UPR_173_R : CardDef := { arcaneToLiving UPR_173_R_meta 3 with status := .full }

/-- Aether Dart, yellow. -/
def UPR_174_Y : CardDef := { arcaneToLiving UPR_174_Y_meta 2 with status := .full }

/-- Aether Dart, blue. -/
def UPR_175_B : CardDef := { arcaneToLiving UPR_175_B_meta 1 with status := .full }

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

/-- Create the printed number of Frostbite tokens for the declared hero. -/
def arcticIncarceration (base : CardDef) (amount : Nat) : CardDef :=
  { base with front := { base.front with playEffect := some {
      targets := [{ kind := .hero }]
      body := .prim (.createToken (.ownerOfSlot 0) FabCards.ELE.Meta.ELE_111_meta.id amount) } } }

/-- Arctic Incarceration, red. -/
def UPR_144_R : CardDef := { arcticIncarceration UPR_144_R_meta 3 with status := .full }

/-- Arctic Incarceration, yellow. -/
def UPR_145_Y : CardDef := { arcticIncarceration UPR_145_Y_meta 2 with status := .full }

/-- Arctic Incarceration, blue. -/
def UPR_146_B : CardDef := { arcticIncarceration UPR_146_B_meta 1 with status := .full }

/-- Destroy the aura, resolve each Opt in sequence, then draw a card. -/
def readTheRipples (base : CardDef) (count : Nat) : CardDef :=
  let sequence := [Effect.prim (.destroy .self_)] ++
    List.replicate count (.prim (.opt .controller 1)) ++ [.prim (.draw .controller (.const 1))]
  WTR.draftCard base [.triggered .onStartOfEndPhase false none none { body := .seqL sequence }]

/-- Offer to exchange one card from hand and keep the printed arsenal Go Again. -/
def tradeIn (base : CardDef) : CardDef :=
  let exchange := Effect.may
    (.discardChosen .controller .any .any (.prim (.draw .controller (.const 1))) .nop) .nop
  WTR.draftCard base [
    .triggered .onAttack false none none {
      body := .ifThen (.zoneEmpty .controller .hand) .nop exchange },
    .static_ (some .playedFromArsenal) .self_ (.grantKeyword .goAgain)]

/-- Read the Ripples, red. -/
def UPR_176_R : CardDef := { readTheRipples UPR_176_R_meta 3 with status := .full }

/-- Read the Ripples, yellow. -/
def UPR_177_Y : CardDef := { readTheRipples UPR_177_Y_meta 2 with status := .full }

/-- Read the Ripples, blue. -/
def UPR_178_B : CardDef := { readTheRipples UPR_178_B_meta 1 with status := .full }

/-- Trade In, red. -/
def UPR_212_R : CardDef := { tradeIn UPR_212_R_meta with status := .full }

/-- Trade In, yellow. -/
def UPR_213_Y : CardDef := { tradeIn UPR_213_Y_meta with status := .full }

/-- Trade In, blue. -/
def UPR_214_B : CardDef := { tradeIn UPR_214_B_meta with status := .full }


/-- Crown of Providence exchanges one card when it defends. -/
def UPR_182 : CardDef := { WTR.draftCard UPR_182_meta [
    .triggered .onDefend false none none { body := .prim (.privateCardMove .cycleHandOrArsenal) }]
  with status := .full }

/-- Card definitions with behavior available in the simulation database. -/
def overrides : List CardDef :=
  [UPR_182, UPR_176_R, UPR_177_Y, UPR_178_B, UPR_212_R, UPR_213_Y, UPR_214_B, UPR_042, UPR_066_R, UPR_067_Y, UPR_068_B,
   UPR_072_R, UPR_073_Y, UPR_074_B,
   UPR_078_R, UPR_079_Y, UPR_080_B,
   UPR_127_R, UPR_128_Y, UPR_129_B,
   UPR_130_R, UPR_131_Y, UPR_132_B,
   UPR_133_R, UPR_134_Y, UPR_135_B,
   UPR_144_R, UPR_145_Y, UPR_146_B, UPR_173_R, UPR_174_Y, UPR_175_B,
   UPR_184, UPR_185, UPR_186,
   UPR_206_R, UPR_207_Y, UPR_208_B, UPR_215_R, UPR_216_Y, UPR_217_B]

/-- Logical cards introduced in Uprising or its launch decks. -/
def uprCards : List CardDef :=
  Meta.allMeta.map fun base => (overrides.find? (fun card => card.id == base.id)).getD base

end FabCards.UPR

end

module

public import FabCards.ARC
public import FabCards.HVY
public import FabCards.PRM.Meta
public import FabCards.WTR

/-!
# LGS local game store promos (`LGS`)

Effect IR overrides for the logical cards first printed in LGS local game store promos (promo release).
-/

@[expose] public section

namespace FabCards.PRM.LGS

open Fab FabCards.PRM.Meta

/-- Banish the top card and create a Runechant when it has the printed color. -/
def jackOLantern (base : CardDef) (color : ColorStrip) : CardDef :=
  { WTR.draftCard base [] (some {
      body := .bindBanishTopCount .controller 1 { color := some color } ⟨0⟩
        (.prim (.createTokenAmount .controller ARC.runechantToken.id (.varVal ⟨0⟩))) })
    with status := .full }

/-- Jack-o'-lantern, red. -/
def LGS_176_R : CardDef := { jackOLantern LGS_176_R_meta .red with status := .full }

/-- Jack-o'-lantern, yellow. -/
def LGS_177_Y : CardDef := { jackOLantern LGS_177_Y_meta .yellow with status := .full }

/-- Jack-o'-lantern, blue. -/
def LGS_178_B : CardDef := { jackOLantern LGS_178_B_meta .blue with status := .full }

/-- Shitty Xmas Present puts a Cracked Bauble on top of the target hero's deck. -/
def LGS_099_Y : CardDef :=
  { WTR.draftCard LGS_099_Y_meta [] (some {
      targets := [{ kind := .hero }]
      body := .prim (.createCard (.ownerOfSlot 0) WTR.WTR_224_Y.id (.const 1) .deckTop) })
    with status := .full }

/-- Gesture of Goodwill lets the protected hero give the protector a token. -/
def LGS_361_B : CardDef :=
  { WTR.draftCard LGS_361_B_meta [
      .triggered .onProtectAnotherHero false none none {
        body := .may (.prim (.permanentControl
          (.transfer .defendingHero .controller { types := [.token] } false none))) .nop } ]
    with status := .full }

/-- Spirit of Christmas has each hero gift a set of tokens to another hero. -/
def LGS_355_B : CardDef :=
  { WTR.draftCard LGS_355_B_meta [] (some {
      body := .prim (.heroGroup (.eachChoosesAnotherHeroForTokens HVY.perforatedTokenCardIds)) })
    with status := .full }

/-- Batter to a Pulp makes large damage unpreventable and crushes an equipment. -/
def LGS_387_R : CardDef :=
  { WTR.draftCard LGS_387_R_meta [
      .static_ none .self_ (.damagePreventionRule (.denyAtLeast 4)),
      .triggered .onCrush false none none {
        targets := [{ kind := .equipment .defendingHero, filter := { missingBaseDefense := true } }]
        body := .prim (.destroy (.slot 0)) } ]
    with status := .full }

/-- Cards in this product whose effect IR is transcribed. -/
def overrides : List CardDef :=
  [LGS_099_Y, LGS_176_R, LGS_177_Y, LGS_178_B, LGS_355_B, LGS_361_B, LGS_387_R]

/-- Logical cards first printed in LGS local game store promos. -/
def lgsCards : List CardDef :=
  [
    LGS_099_Y_meta, LGS_176_R_meta, LGS_177_Y_meta, LGS_178_B_meta, LGS_355_B_meta, LGS_360_Y_meta,
    LGS_361_B_meta, LGS_387_R_meta
  ].map fun base => (overrides.find? (fun card => card.id == base.id)).getD base

end FabCards.PRM.LGS

end

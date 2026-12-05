module

public import FabCards.ThroughMpa
public import FabCards.ARD
public import FabCards.PRM
public import FabCards.SPW

/-!
# Catalog through the Armory Deck products

Appends the Armory Deck logical cards, the Smash Palace - Chorus of Steel cards, and the
constructed and special-use promo cards to the cumulative catalog through Mastery Pack Assassin.
The LSS promos stay registered with Arcane Rising (`ThroughArc`), so their prefix is checked there.
-/

@[expose] public section

namespace FabCards

open Fab

/-- Armory Deck, Smash Palace, and promo cards implemented after the booster-era releases. -/
def armoryAdditions : List CardDef :=
  ARD.ardCards ++ PRM.prmCards ++ SPW.spwCards

/-- The prefix list covered by `armoryAdditions`. -/
def armoryCatalogCodes : List String :=
  [ "AAC", "AAZ", "AHA", "AIO", "AJV", "AKO", "AMX", "AOL", "APR", "APS", "ARR"
  , "ASB", "ASR", "AST", "AVS", "AZS", "FAB", "HER", "JDG", "LGS", "SPW" ]

/-- Logical cards through the Armory Deck products. -/
def throughArmoryDB : CardDB :=
  ⟨armoryAdditions ++ throughMpaDB.cards⟩

/-- The collector-code prefixes guaranteed by the cumulative card database. -/
def throughArmoryCatalogCodes : List String :=
  armoryCatalogCodes ++ throughMpaCatalogCodes

private theorem armoryAdditions_wf : (⟨armoryAdditions⟩ : CardDB).WF := by
  decide +kernel

private theorem armoryCodes : (⟨armoryAdditions⟩ : CardDB).catalogCodesIn armoryCatalogCodes :=
  CardDB.catalogCodesIn_of_check (by decide +kernel)

/-- Every logical ID uses a recorded collector-code prefix. -/
theorem throughArmoryCatalogCodes_valid : throughArmoryDB.catalogCodesIn throughArmoryCatalogCodes :=
  CardDB.catalogCodesIn_append armoryCodes throughMpaCatalogCodes_valid

/-- The cumulative catalog preserves unique logical IDs and static card validity. -/
theorem throughArmoryDB_wf : throughArmoryDB.WF :=
  CardDB.append_wf_of_catalogCodes armoryAdditions_wf throughMpaDB_wf
    armoryCodes throughMpaCatalogCodes_valid (by decide +kernel)

end FabCards

end

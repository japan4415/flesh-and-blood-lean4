module

public import FabCards.ThroughCru
public import FabCards.MON

@[expose] public section

namespace FabCards

open Fab

/-- Logical cards through the Monarch booster and its four launch-day Blitz decks. -/
def throughMonDB : CardDB :=
  ⟨MON.monCards ++ throughCruDB.cards⟩

/-- The collector-code prefixes guaranteed by the cumulative card database. -/
def throughMonCatalogCodes : List String :=
  ["MON", "BOL", "CHN", "LEV", "PSM"] ++ throughCruCatalogCodes

private theorem monCards_wf : (⟨MON.monCards⟩ : CardDB).WF := by decide +kernel

private theorem monCodes : (⟨MON.monCards⟩ : CardDB).catalogCodesIn ["MON", "BOL", "CHN", "LEV", "PSM"] :=
  CardDB.catalogCodesIn_of_check (by decide +kernel)

/-- Every logical ID uses a recorded collector-code prefix. -/
theorem throughMonCatalogCodes_valid : throughMonDB.catalogCodesIn throughMonCatalogCodes :=
  CardDB.catalogCodesIn_append monCodes throughCruCatalogCodes_valid

/-- The cumulative catalog preserves unique logical IDs and static card validity. -/
theorem throughMonDB_wf : throughMonDB.WF :=
  CardDB.append_wf_of_catalogCodes monCards_wf throughCruDB_wf
    monCodes throughCruCatalogCodes_valid (by decide +kernel)

end FabCards

end

module

public import FabCards.ThroughMon
public import FabCards.ELE

@[expose] public section

namespace FabCards

open Fab

/-- Logical cards through the Tales of Aria booster and its three launch decks. -/
def throughEleDB : CardDB :=
  ⟨ELE.eleCards ++ throughMonDB.cards⟩

/-- The collector-code prefixes guaranteed by the cumulative card database. -/
def throughEleCatalogCodes : List String :=
  ["ELE"] ++ throughMonCatalogCodes

private theorem eleCards_wf : (⟨ELE.eleCards⟩ : CardDB).WF := by decide +kernel

private theorem eleCodes : (⟨ELE.eleCards⟩ : CardDB).catalogCodesIn ["ELE"] :=
  CardDB.catalogCodesIn_of_check (by decide +kernel)

/-- Every logical ID uses a recorded collector-code prefix. -/
theorem throughEleCatalogCodes_valid : throughEleDB.catalogCodesIn throughEleCatalogCodes :=
  CardDB.catalogCodesIn_append eleCodes throughMonCatalogCodes_valid

/-- The cumulative catalog preserves unique logical IDs and static card validity. -/
theorem throughEleDB_wf : throughEleDB.WF :=
  CardDB.append_wf_of_catalogCodes eleCards_wf throughMonDB_wf
    eleCodes throughMonCatalogCodes_valid (by decide +kernel)

end FabCards

end

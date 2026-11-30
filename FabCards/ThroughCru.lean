module

public import FabCards.ThroughArc
public import FabCards.CRU

@[expose] public section

namespace FabCards

open Fab

/-- Logical cards through the launch of Crucible of War, including its metadata catalog. -/
def throughCruDB : CardDB :=
  ⟨CRU.cruCards ++ throughArcDB.cards⟩

/-- The collector-code prefixes guaranteed by the cumulative card database. -/
def throughCruCatalogCodes : List String :=
  ["CRU"] ++ throughArcCatalogCodes

private theorem cruCards_wf : (⟨CRU.cruCards⟩ : CardDB).WF := by decide +kernel

private theorem cruCodes : (⟨CRU.cruCards⟩ : CardDB).catalogCodesIn ["CRU"] :=
  CardDB.catalogCodesIn_of_check (by decide +kernel)

/-- Every logical ID uses a recorded collector-code prefix. -/
theorem throughCruCatalogCodes_valid : throughCruDB.catalogCodesIn throughCruCatalogCodes :=
  CardDB.catalogCodesIn_append cruCodes throughArcCatalogCodes_valid

/-- The cumulative catalog preserves unique logical IDs and static card validity. -/
theorem throughCruDB_wf : throughCruDB.WF :=
  CardDB.append_wf_of_catalogCodes cruCards_wf throughArcDB_wf
    cruCodes throughArcCatalogCodes_valid (by decide +kernel)

end FabCards

end

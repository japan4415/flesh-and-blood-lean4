module

public import FabCards.ThroughEle
public import FabCards.EVR

@[expose] public section

namespace FabCards

open Fab

/-- Logical cards through the Everfest booster. -/
def throughEvrDB : CardDB :=
  ⟨EVR.evrCards ++ throughEleDB.cards⟩

/-- The collector-code prefixes guaranteed by the cumulative card database. -/
def throughEvrCatalogCodes : List String :=
  ["EVR"] ++ throughEleCatalogCodes

private theorem evrCards_wf : (⟨EVR.evrCards⟩ : CardDB).WF := by decide +kernel

private theorem evrCodes : (⟨EVR.evrCards⟩ : CardDB).catalogCodesIn ["EVR"] :=
  CardDB.catalogCodesIn_of_check (by decide +kernel)

/-- Every logical ID uses a recorded collector-code prefix. -/
theorem throughEvrCatalogCodes_valid : throughEvrDB.catalogCodesIn throughEvrCatalogCodes :=
  CardDB.catalogCodesIn_append evrCodes throughEleCatalogCodes_valid

/-- The cumulative catalog preserves unique logical IDs and static card validity. -/
theorem throughEvrDB_wf : throughEvrDB.WF :=
  CardDB.append_wf_of_catalogCodes evrCards_wf throughEleDB_wf
    evrCodes throughEleCatalogCodes_valid (by decide +kernel)

end FabCards

end

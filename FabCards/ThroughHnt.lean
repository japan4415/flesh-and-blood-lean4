module

public import FabCards.ThroughRos
public import FabCards.HNT

@[expose] public section

namespace FabCards

open Fab

/-- Logical cards through The Hunted. -/
def throughHntDB : CardDB :=
  ⟨HNT.hntCards ++ throughRosDB.cards⟩

/-- The collector-code prefixes guaranteed by the cumulative card database. -/
def throughHntCatalogCodes : List String :=
  ["HNT", "ARK"] ++ throughRosCatalogCodes

private theorem hntCards_wf : (⟨HNT.hntCards⟩ : CardDB).WF := by
  decide +kernel

private theorem hntCodes : (⟨HNT.hntCards⟩ : CardDB).catalogCodesIn ["HNT", "ARK"] :=
  CardDB.catalogCodesIn_of_check (by decide +kernel)

/-- Every logical ID uses a recorded collector-code prefix. -/
theorem throughHntCatalogCodes_valid : throughHntDB.catalogCodesIn throughHntCatalogCodes :=
  CardDB.catalogCodesIn_append hntCodes throughRosCatalogCodes_valid

/-- The cumulative catalog preserves unique logical IDs and static card validity. -/
theorem throughHntDB_wf : throughHntDB.WF :=
  CardDB.append_wf_of_catalogCodes hntCards_wf throughRosDB_wf
    hntCodes throughRosCatalogCodes_valid (by decide +kernel)

end FabCards

end

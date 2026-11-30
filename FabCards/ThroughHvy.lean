module

public import FabCards.ThroughEvo
public import FabCards.HVY

@[expose] public section

namespace FabCards

open Fab

/-- Logical cards through Heavy Hitters. -/
def throughHvyDB : CardDB :=
  ⟨HVY.hvyCards ++ throughEvoDB.cards⟩

/-- The collector-code prefixes guaranteed by the cumulative card database. -/
def throughHvyCatalogCodes : List String :=
  ["HVY"] ++ throughEvoCatalogCodes

private theorem hvyCards_wf : (⟨HVY.hvyCards⟩ : CardDB).WF := by decide +kernel

private theorem hvyCodes : (⟨HVY.hvyCards⟩ : CardDB).catalogCodesIn ["HVY"] :=
  CardDB.catalogCodesIn_of_check (by decide +kernel)

/-- Every logical ID uses a recorded collector-code prefix. -/
theorem throughHvyCatalogCodes_valid : throughHvyDB.catalogCodesIn throughHvyCatalogCodes :=
  CardDB.catalogCodesIn_append hvyCodes throughEvoCatalogCodes_valid

/-- The cumulative catalog preserves unique logical IDs and static card validity. -/
theorem throughHvyDB_wf : throughHvyDB.WF :=
  CardDB.append_wf_of_catalogCodes hvyCards_wf throughEvoDB_wf
    hvyCodes throughEvoCatalogCodes_valid (by decide +kernel)

end FabCards

end

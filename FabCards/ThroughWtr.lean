module

public import FabCards.Registry
public import FabCards.IRA
public import FabCards.CatalogProof

@[expose] public section

namespace FabCards

open Fab

/-- Logical cards implemented through the original Welcome to Rathe release. -/
def throughWtrDB : CardDB :=
  ⟨IRA.iraCards ++ wtrDB.cards⟩

/-- The collector-code prefixes guaranteed by the cumulative card database. -/
def throughWtrCatalogCodes : List String := ["IRA", "WTR"]

private theorem iraCards_wf : (⟨IRA.iraCards⟩ : CardDB).WF := by decide +kernel

private theorem iraCodes : (⟨IRA.iraCards⟩ : CardDB).catalogCodesIn ["IRA"] :=
  CardDB.catalogCodesIn_of_check (by decide +kernel)

private theorem wtrCodes : wtrDB.catalogCodesIn ["WTR"] :=
  CardDB.catalogCodesIn_of_check (by decide +kernel)

/-- Every logical ID uses a recorded collector-code prefix. -/
theorem throughWtrCatalogCodes_valid : throughWtrDB.catalogCodesIn throughWtrCatalogCodes :=
  CardDB.catalogCodesIn_append iraCodes wtrCodes

/-- The combined database has unique card identifiers and valid static IR. -/
theorem throughWtrDB_wf : throughWtrDB.WF :=
  CardDB.append_wf_of_catalogCodes iraCards_wf wtrDB_wf iraCodes wtrCodes (by decide +kernel)

end FabCards

end

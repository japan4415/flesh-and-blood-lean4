module

public import FabCards.ThroughDyn
public import FabCards.OUT

@[expose] public section

namespace FabCards

open Fab

/-- Logical cards through Outsiders and its launch decks. -/
def throughOutDB : CardDB :=
  ⟨OUT.outCards ++ throughDynDB.cards⟩

/-- The collector-code prefixes guaranteed by the cumulative card database. -/
def throughOutCatalogCodes : List String :=
  ["OUT"] ++ throughDynCatalogCodes

private theorem outCards_wf : (⟨OUT.outCards⟩ : CardDB).WF := by decide +kernel

private theorem outCodes : (⟨OUT.outCards⟩ : CardDB).catalogCodesIn ["OUT"] :=
  CardDB.catalogCodesIn_of_check (by decide +kernel)

/-- Every logical ID uses a recorded collector-code prefix. -/
theorem throughOutCatalogCodes_valid : throughOutDB.catalogCodesIn throughOutCatalogCodes :=
  CardDB.catalogCodesIn_append outCodes throughDynCatalogCodes_valid

/-- The cumulative catalog preserves unique logical IDs and static card validity. -/
theorem throughOutDB_wf : throughOutDB.WF :=
  CardDB.append_wf_of_catalogCodes outCards_wf throughDynDB_wf
    outCodes throughDynCatalogCodes_valid (by decide +kernel)

end FabCards

end

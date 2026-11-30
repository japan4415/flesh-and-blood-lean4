module

public import FabCards.ThroughCru
public import FabCards.MON

@[expose] public section

namespace FabCards

open Fab

/-- Logical cards through the Monarch booster and its four launch-day Blitz decks. -/
def throughMonDB : CardDB :=
  ⟨MON.monCards ++ throughCruDB.cards⟩

private def monId (id : CardId) : Bool :=
  match id.val.toList with
  | 'M' :: 'O' :: 'N' :: '_' :: _
  | 'B' :: 'O' :: 'L' :: '_' :: _
  | 'C' :: 'H' :: 'N' :: '_' :: _
  | 'L' :: 'E' :: 'V' :: '_' :: _
  | 'P' :: 'S' :: 'M' :: '_' :: _ => true
  | _ => false

private theorem monCards_wf : (⟨MON.monCards⟩ : CardDB).WF := by
  decide +kernel

private theorem monCards_tagged : (MON.monCards.map CardDef.id).all monId = true := by
  decide +kernel

private theorem throughCruCards_not_mon : (throughCruDB.cards.map CardDef.id).all
    (fun id => !monId id) = true := by
  decide +kernel

/-- The release preserves unique logical IDs and the catalog's static checks. -/
theorem throughMonDB_wf : throughMonDB.WF :=
  CardDB.append_wf_of_separated_ids ⟨MON.monCards⟩ throughCruDB monId
    monCards_wf throughCruDB_wf monCards_tagged throughCruCards_not_mon

end FabCards

end

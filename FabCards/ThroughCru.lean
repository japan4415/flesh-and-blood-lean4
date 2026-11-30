module

public import FabCards.ThroughArc
public import FabCards.CRU

@[expose] public section

namespace FabCards

open Fab

/-- Logical cards through the launch of Crucible of War, including its metadata catalog. -/
def throughCruDB : CardDB :=
  ⟨CRU.cruCards ++ throughArcDB.cards⟩

private def cruId (id : CardId) : Bool :=
  match id.val.toList with
  | 'C' :: 'R' :: 'U' :: '_' :: _ => true
  | _ => false

private theorem cruCards_wf : (⟨CRU.cruCards⟩ : CardDB).WF := by
  decide +kernel

private theorem cruCards_tagged : (CRU.cruCards.map CardDef.id).all cruId = true := by
  decide +kernel

private theorem throughArcCards_not_cru : (throughArcDB.cards.map CardDef.id).all
    (fun id => !cruId id) = true := by
  decide +kernel

/-- The combined database preserves ID uniqueness and the static checks of each set. -/
theorem throughCruDB_wf : throughCruDB.WF :=
  CardDB.append_wf_of_separated_ids ⟨CRU.cruCards⟩ throughArcDB cruId
    cruCards_wf throughArcDB_wf cruCards_tagged throughArcCards_not_cru

end FabCards

end

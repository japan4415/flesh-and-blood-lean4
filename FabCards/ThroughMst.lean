module

public import FabCards.ThroughHvy
public import FabCards.MST

@[expose] public section

namespace FabCards

open Fab

/-- Logical cards through Part the Mistveil. -/
def throughMstDB : CardDB :=
  ⟨MST.mstCards ++ throughHvyDB.cards⟩

private def mstId (id : CardId) : Bool :=
  match id.val.toList with
  | 'M' :: 'S' :: 'T' :: '_' :: _ => true
  | _ => false

private theorem mstCards_wf : (⟨MST.mstCards⟩ : CardDB).WF := by
  decide +kernel

private theorem mstCards_tagged : (MST.mstCards.map CardDef.id).all mstId = true := by
  decide +kernel

private theorem throughHvyCards_not_mst : (throughHvyDB.cards.map CardDef.id).all
    (fun id => !mstId id) = true := by
  decide +kernel

/-- Part the Mistveil preserves unique logical IDs and static card validity. -/
theorem throughMstDB_wf : throughMstDB.WF :=
  CardDB.append_wf_of_separated_ids ⟨MST.mstCards⟩ throughHvyDB mstId
    mstCards_wf throughHvyDB_wf mstCards_tagged throughHvyCards_not_mst

end FabCards

end

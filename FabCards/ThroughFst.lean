module

public import FabCards.ThroughMst
public import FabCards.FST

@[expose] public section

namespace FabCards

open Fab

/-- Logical cards through 1st Strike. -/
def throughFstDB : CardDB :=
  ⟨FST.firstStrikeCards ++ throughMstDB.cards⟩

private def fstId (id : CardId) : Bool :=
  match id.val.toList with
  | 'A' :: 'U' :: 'R' :: '_' :: _ => true
  | 'T' :: 'E' :: 'R' :: '_' :: _ => true
  | _ => false

private theorem firstStrikeCards_wf : (⟨FST.firstStrikeCards⟩ : CardDB).WF := by
  decide +kernel

private theorem firstStrikeCards_tagged : (FST.firstStrikeCards.map CardDef.id).all fstId = true := by
  decide +kernel

private theorem throughMstCards_not_fst : (throughMstDB.cards.map CardDef.id).all
    (fun id => !fstId id) = true := by
  decide +kernel

/-- 1st Strike preserves unique logical IDs and static card validity. -/
theorem throughFstDB_wf : throughFstDB.WF :=
  CardDB.append_wf_of_separated_ids ⟨FST.firstStrikeCards⟩ throughMstDB fstId
    firstStrikeCards_wf throughMstDB_wf firstStrikeCards_tagged throughMstCards_not_fst

end FabCards

end

module

public import FabCards.ThroughDtd
public import FabCards.TCC

@[expose] public section

namespace FabCards

open Fab

/-- Logical cards through Round the Table. -/
def throughTccDB : CardDB :=
  ⟨TCC.tccCards ++ throughDtdDB.cards⟩

private def tccId (id : CardId) : Bool :=
  match id.val.toList with
  | 'T' :: 'C' :: 'C' :: '_' :: _ => true
  | _ => false

private theorem tccCards_wf : (⟨TCC.tccCards⟩ : CardDB).WF := by
  decide +kernel

private theorem tccCards_tagged : (TCC.tccCards.map CardDef.id).all tccId = true := by
  decide +kernel

private theorem throughDtdCards_not_tcc : (throughDtdDB.cards.map CardDef.id).all
    (fun id => !tccId id) = true := by
  decide +kernel

/-- Round the Table preserves unique logical IDs and static card validity. -/
theorem throughTccDB_wf : throughTccDB.WF :=
  CardDB.append_wf_of_separated_ids ⟨TCC.tccCards⟩ throughDtdDB tccId
    tccCards_wf throughDtdDB_wf tccCards_tagged throughDtdCards_not_tcc

end FabCards

end

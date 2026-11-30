module

public import FabCards.ThroughRvd
public import FabCards.UPR

@[expose] public section

namespace FabCards

open Fab

/-- Logical cards through Uprising and its two launch decks. -/
def throughUprDB : CardDB :=
  ⟨UPR.uprCards ++ throughRvdDB.cards⟩

private def uprId (id : CardId) : Bool :=
  match id.val.toList with
  | 'U' :: 'P' :: 'R' :: '_' :: _
  | 'F' :: 'A' :: 'I' :: '_' :: _
  | 'D' :: 'R' :: 'O' :: '_' :: _ => true
  | _ => false

private theorem uprCards_wf : (⟨UPR.uprCards⟩ : CardDB).WF := by
  decide +kernel

private theorem uprCards_tagged : (UPR.uprCards.map CardDef.id).all uprId = true := by
  decide +kernel

private theorem throughRvdCards_not_upr : (throughRvdDB.cards.map CardDef.id).all
    (fun id => !uprId id) = true := by
  decide +kernel

/-- Uprising preserves unique logical IDs and static card validity. -/
theorem throughUprDB_wf : throughUprDB.WF :=
  CardDB.append_wf_of_separated_ids ⟨UPR.uprCards⟩ throughRvdDB uprId
    uprCards_wf throughRvdDB_wf uprCards_tagged throughRvdCards_not_upr

end FabCards

end

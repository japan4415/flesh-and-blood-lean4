module

public import FabCards.ThroughDyn
public import FabCards.OUT

@[expose] public section

namespace FabCards

open Fab

/-- Logical cards through Outsiders and its launch decks. -/
def throughOutDB : CardDB :=
  ⟨OUT.outCards ++ throughDynDB.cards⟩

private def outId (id : CardId) : Bool :=
  match id.val.toList with
  | 'O' :: 'U' :: 'T' :: '_' :: _ => true
  | _ => false

private theorem outCards_wf : (⟨OUT.outCards⟩ : CardDB).WF := by
  decide +kernel

private theorem outCards_tagged : (OUT.outCards.map CardDef.id).all outId = true := by
  decide +kernel

private theorem throughDynCards_not_out : (throughDynDB.cards.map CardDef.id).all
    (fun id => !outId id) = true := by
  decide +kernel

/-- Outsiders and its launch decks preserve unique logical IDs and static card validity. -/
theorem throughOutDB_wf : throughOutDB.WF :=
  CardDB.append_wf_of_separated_ids ⟨OUT.outCards⟩ throughDynDB outId
    outCards_wf throughDynDB_wf outCards_tagged throughDynCards_not_out

end FabCards

end

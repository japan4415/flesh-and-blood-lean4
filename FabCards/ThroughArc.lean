module

public import FabCards.ThroughWtr
public import FabCards.LSS
public import FabCards.ARC

@[expose] public section

namespace FabCards

open Fab

/-- Arcane Rising cards and the special-use promo registered before their release. -/
def throughArcAdditions : List CardDef :=
  LSS.LSS_002_Y :: ARC.arcCards

/-- Verified logical cards and special-use promos registered through Arcane Rising so far. -/
def throughArcDB : CardDB :=
  ⟨throughArcAdditions ++ throughWtrDB.cards⟩

private def arcAdditionId (id : CardId) : Bool :=
  match id.val.toList with
  | 'A' :: 'R' :: 'C' :: '_' :: _ | 'L' :: 'S' :: 'S' :: '_' :: _ => true
  | _ => false

private theorem throughArcAdditions_wf : (⟨throughArcAdditions⟩ : CardDB).WF := by
  decide +kernel

private theorem throughArcAdditions_tagged :
    (throughArcAdditions.map CardDef.id).all arcAdditionId = true := by
  decide +kernel

private theorem throughWtrCards_not_tagged :
    (throughWtrDB.cards.map CardDef.id).all (fun id => !arcAdditionId id) = true := by
  decide +kernel

/-- Registered card IDs are unique and the effect syntax of each registered card is valid. -/
theorem throughArcDB_wf : throughArcDB.WF :=
  CardDB.append_wf_of_separated_ids ⟨throughArcAdditions⟩ throughWtrDB arcAdditionId
    throughArcAdditions_wf throughWtrDB_wf throughArcAdditions_tagged throughWtrCards_not_tagged

end FabCards

end

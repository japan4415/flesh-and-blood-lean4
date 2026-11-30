module

public import FabCards.ThroughFst
public import FabCards.ROS

@[expose] public section

namespace FabCards

open Fab

/-- Logical cards through Rosetta. -/
def throughRosDB : CardDB :=
  ⟨ROS.rosCards ++ throughFstDB.cards⟩

private def rosId (id : CardId) : Bool :=
  match id.val.toList with
  | 'R' :: 'O' :: 'S' :: '_' :: _ => true
  | _ => false

private theorem rosCards_wf : (⟨ROS.rosCards⟩ : CardDB).WF := by
  decide +kernel

private theorem rosCards_tagged : (ROS.rosCards.map CardDef.id).all rosId = true := by
  decide +kernel

private theorem throughFstCards_not_ros : (throughFstDB.cards.map CardDef.id).all
    (fun id => !rosId id) = true := by
  decide +kernel

/-- Rosetta preserves unique logical IDs and static card validity. -/
theorem throughRosDB_wf : throughRosDB.WF :=
  CardDB.append_wf_of_separated_ids ⟨ROS.rosCards⟩ throughFstDB rosId
    rosCards_wf throughFstDB_wf rosCards_tagged throughFstCards_not_ros

end FabCards

end

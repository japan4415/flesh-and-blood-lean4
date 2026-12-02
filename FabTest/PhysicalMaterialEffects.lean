module

import FabCards.EVO
import FabCards.MST
import FabCards.ROS
import FabTest.CruSimulationFixtures
meta import FabCards.EVO
meta import FabCards.MST
meta import FabCards.ROS
meta import FabTest.CruSimulationFixtures

namespace FabTest.PhysicalMaterialEffects

open Fab FabCards FabTest.CruSimulationFixtures

private def dusts : List (CardDef × String) :=
  [(DYN.DYN_002_R, "Themai"), (DYN.DYN_003_R, "Vynserakai"), (DYN.DYN_004_R, "Nekria"),
   (EVO.EVO_246_R, "Cromai"), (MST.MST_235_R, "Miragai"), (ROS.ROS_252_R, "Ouvia")]

private def sands := [UPR.UPR_036_R, UPR.UPR_037_Y, UPR.UPR_038_B]
private def ashwing := UPR.UPR_042
private def bender := DYN.DYN_089

private def permanent (name : String) : CardDef :=
  { id := ⟨"fixture-mat-" ++ name⟩
    front := { name, types := [.action], subtypes := [.ally], life := some 3, power := some 2 } }

private def table (additional : List CardDef := []) : GameState :=
  let s : GameState := {
    config := .ccDuel, cards := ⟨dusts.map Prod.fst ++ sands ++ [ashwing, bender] ++ additional⟩
    active := some payer, turnOrder := [payer, opponent], turn := 4, phase := .actionPhase
    pending := [.priority payer 0] }
  ((s.setLife payer 40).setLife opponent 40).setPool payer { resources := 10, actionPoints := 6 }

private def putUnder (s : GameState) (card : CardDef) (host : ObjId) : Option (GameState × ObjId) := do
  let (s, id) ← placeCard s payer .subcards card
  return (rehostSubcards s [id] host, id)

private def phantasm (s : GameState) (id : ObjId) : Bool :=
  (s.characteristics id).any (·.keywords.contains .phantasm)

private def act (kind : ActionKind) : Action := ⟨.player payer, kind⟩

private def affinity (dust : CardDef) (name : String) : Option Bool := do
  let native := permanent name
  let visitor := permanent "Visiting ally"
  let (s, sameName) ← placeCard (table [native, visitor]) payer .permanent native
  let (s, differs) ← placeCard s payer .permanent visitor
  let (s, _) ← putUnder s dust sameName
  let (s, material) ← putUnder s dust differs
  let rename : ContinuousEffect := {
    id := 0, source := differs, controller := payer, target := .obj differs
    op := .setName name, duration := .thisTurn, timestamp := ⟨0⟩ }
  let renamed := { s with activeEffects := [rename] }
  let (removed, _) ← moveObj s material (.player payer .graveyard)
  return dust.front.wfBool && !phantasm s sameName && phantasm s differs &&
    !phantasm renamed differs && !phantasm removed differs

#guard dusts.all fun (dust, name) => affinity dust name == some true

private def basePowerUnchanged : Option Bool := do
  let card := permanent "Test power"
  let (s, host) ← placeCard (table [card]) payer .permanent card
  let (s, material) ← putUnder s bender host
  let active ← s.characteristics host
  let (gone, _) ← moveObj s material (.player payer .graveyard)
  let restored ← gone.characteristics host
  return bender.front.wfBool && active.basePower == some 2 && active.power == some 3 &&
    restored.basePower == some 2 && restored.power == some 2

#guard basePowerUnchanged == some true

private def transform (sand : CardDef) (power : Nat) : Option Bool := do
  let dust := DYN.DYN_003_R
  let (s, dustId) ← placeInHand (table []) payer dust
  let installed ← runActions s (act (.playCard dustId) :: passBoth)
  let [material] := installed.zone (.player payer .permanent) | none
  let (ready, card) ← placeInHand installed payer sand
  let announced ← runActions ready [act (.playCard card), act (.pickObjectTarget material)]
  let completed ← runActions announced passBoth
  let [wing] := completed.zone (.player payer .permanent) | none
  let [underWing] := completed.zone (.player payer .subcards) | none
  let ended := completed.expireEffects .thisTurn
  return sand.front.wfBool && (completed.cardDefOf? wing).any (·.id == ashwing.id) &&
    (completed.cardDefOf? underWing).any (·.id == dust.id) &&
    (completed.obj? underWing).any (·.subCardOf == some wing) &&
    phantasm completed wing && (completed.characteristics wing).any (fun c =>
      c.basePower == some 1 && c.power == some (1 + Int.ofNat power)) &&
    (ended.characteristics wing).any (·.power == some 1)

#guard (sands.zip [3, 2, 1]).all fun (card, power) => transform card power == some true

end FabTest.PhysicalMaterialEffects

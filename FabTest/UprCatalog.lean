module

import FabCards.EarlyPrintings
import FabCards.ThroughUpr
import Fab.Rules.Advanced
import FabTest.CruSimulationFixtures
meta import FabCards.EarlyPrintings
meta import FabCards.ThroughUpr
meta import Fab.Rules.Advanced
meta import FabTest.CruSimulationFixtures

open Fab FabCards

private def collector (code : String) (index : Nat) : String :=
  let digits := toString index
  code ++ String.ofList (List.replicate (3 - digits.length) '0') ++ digits

private def numbers : List String :=
  (List.range 226).map (collector "UPR") ++
  (List.range 27).map (fun n => collector "FAI" (n + 1)) ++
  (List.range 28).map (fun n => collector "DRO" (n + 1))

private def ids : List CardId := numbers.filterMap earlyPrintingCardId?

private def printing (code : String) : Option CardDef :=
  (earlyPrintingCardId? code).bind throughUprDB.find?

#guard ids.length == 281 && ids.eraseDups.length == 238
#guard ids.all (fun id => (throughUprDB.find? id).isSome)
#guard UPR.uprCards.length == 220 && throughUprDB.cards.length == 1612
#guard (UPR.uprCards.filter (·.back.isSome)).length == 12
#guard (List.range 12).all fun n =>
  (printing (collector "UPR" (n + 6))).any fun card =>
    card.front.hasType .action && card.front.hasSubtype .invocation &&
      card.back.any (fun reverse => reverse.hasSubtype .ally && reverse.hasSubtype .dragon)
#guard (printing "UPR006").any (fun card => card.back.any (fun reverse => reverse.life == some 6))
#guard earlyPrintingCardId? "UPR103" == some ⟨"EVR_120"⟩
#guard (printing "UPR225").any (fun card => card.front.hasType .placeholder)
#guard earlyPrintingCardId? "UPR226" == none

private def transformedInvocation : Option Bool := do
  let card ← printing "UPR006"
  let owner : PlayerId := ⟨0⟩
  let board : GameState := { config := GameConfig.ccDuel, cards := throughUprDB }
  let (entered, objectId) ← FabTest.CruSimulationFixtures.placeCard board owner .permanent card
  let transformed := transformObject entered objectId
  let restored := transformObject transformed objectId
  return entered.locate objectId == some (.player owner .permanent) &&
    transformed.locate objectId == entered.locate objectId &&
    (entered.objectFace? objectId).any (·.hasSubtype .invocation) &&
    (transformed.objectFace? objectId).any (fun face =>
      face.hasSubtype .dragon && face.hasSubtype .ally && face.power == some 6 && face.life == some 6) &&
    restored.objectFace? objectId == entered.objectFace? objectId

#guard transformedInvocation == some true

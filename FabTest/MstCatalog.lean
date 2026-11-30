module

import FabCards.EarlyPrintings
import FabCards.ThroughMst
meta import FabCards.EarlyPrintings
meta import FabCards.ThroughMst

open Fab FabCards

private def collector (code : String) (n : Nat) : String :=
  let digits := toString n
  code ++ String.ofList (List.replicate (3 - digits.length) '0') ++ digits

private def printing (number : String) : Option CardDef :=
  (earlyPrintingCardId? number).bind throughMstDB.find?

#guard MST.mstCards.length == 214 && throughMstDB.cards.length == 2973
#guard (List.range 240).all fun n => (printing (collector "MST" n)).isSome
#guard earlyPrintingCardId? "MST239" == some ⟨"WTR_079"⟩
#guard earlyPrintingCardId? "JA_MST239" == some ⟨"WTR_079"⟩
#guard ["ENG", "NUU", "ZEN"].all fun code =>
  (List.range 29).all (fun n => (printing (collector code (n + 1))).isSome) &&
    (printing (collector code 30)).isNone

private def transcendFaces : List Nat := [0, 10, 32, 53] ++ (List.range 8).map (· + 95)
#guard transcendFaces.all fun n =>
  (printing (collector "MST" n)).any (fun card => card.front.keywords.contains .transcend &&
    card.back.any (fun back => back.name == "Inner Chi" && back.hasType .resource &&
      back.hasSubtype .chi && back.pitch == some 3 && back.pitchAsset == .chi))
#guard ["ENG025", "ENG026", "ENG027", "ENG028", "NUU026", "NUU027",
  "ZEN025", "ZEN026", "ZEN027", "ZEN028"].all fun number =>
    (printing number).any (fun card => card.back.any (·.pitchAsset == .chi))

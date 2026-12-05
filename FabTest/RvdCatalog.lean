module

import FabCards.EarlyPrintings
import FabCards.ThroughRvd
meta import FabCards.EarlyPrintings
meta import FabCards.ThroughRvd

open Fab FabCards

private def printing (code : String) (n : Nat) : String :=
  let digits := toString n
  code ++ String.ofList (List.replicate (3 - digits.length) '0') ++ digits

private def numbers : List String :=
  (List.range 27).map (fun n => printing "RVD" (n + 1)) ++
  (List.range 28).map (fun n => printing "DVR" (n + 1))

private def ids : List CardId := numbers.filterMap earlyPrintingCardId?

#guard numbers.length == 55 && ids.length == 55 && ids.eraseDups.length == 53
#guard ids.all (fun id => (throughRvdDB.find? id).isSome)
#guard RVD.rvdCards.length == 22 && throughRvdDB.cards.length == 1392
#guard earlyPrintingCardId? "RVD001" == some ⟨"WTR_002"⟩
#guard earlyPrintingCardId? "DVR004" == earlyPrintingCardId? "RVD004"
#guard earlyPrintingCardId? "DVR027" == earlyPrintingCardId? "RVD027"
#guard earlyPrintingCardId? "RVD011" == some ⟨"EVR_008_R"⟩
#guard earlyPrintingCardId? "DVR028" == some ⟨"WTR_225"⟩
#guard earlyPrintingCardId? "RVD028" == none && earlyPrintingCardId? "DVR029" == none
#guard earlyPrintingCardId? "1HP427" == some ⟨"WTR_225"⟩

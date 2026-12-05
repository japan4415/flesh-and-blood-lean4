module

import FabCards.EarlyPrintings
import FabCards.ThroughEvr
meta import FabCards.EarlyPrintings
meta import FabCards.ThroughEvr

open Fab FabCards

private def number (n : Nat) : String :=
  let digits := toString n
  "EVR" ++ String.ofList (List.replicate (3 - digits.length) '0') ++ digits

private def findPrinting (collector : String) : Option CardDef :=
  (earlyPrintingCardId? collector).bind throughEvrDB.find?

#guard (List.range 198).all fun n => (findPrinting (number n)).isSome
#guard ((List.range 198).filterMap (earlyPrintingCardId? ∘ number)).eraseDups.length == 198
#guard EVR.evrCards.length == 191 && throughEvrDB.cards.length == 1370
#guard earlyPrintingCardId? "EVR198" == none
#guard earlyPrintingCardId? "EVR036" == some ⟨"WTR_075"⟩
#guard earlyPrintingCardId? "EVR119" == some ⟨"ARC_112"⟩
#guard earlyPrintingCardId? "EVR153" == some ⟨"MON_104"⟩
#guard earlyPrintingCardId? "EVR154" == some ⟨"ARC_150"⟩
#guard earlyPrintingCardId? "EVR194" == some ⟨"CRU_197"⟩
#guard earlyPrintingCardId? "EVR196" == some ⟨"WTR_225"⟩
#guard earlyPrintingCardId? "EVR197" == some ⟨"ELE_111"⟩
#guard (findPrinting "EVR017").any fun card =>
  card.front.keywords.contains (.essence [.talent .earth, .talent .ice, .talent .lightning])
#guard (findPrinting "EVR021").any fun card => card.front.keywords.contains (.heave 3)
#guard (findPrinting "EVR022").any fun card => card.front.xCostFactor == 3

#guard earlyPrintingCardId? "FAB056" == earlyPrintingCardId? "EVR195"
#guard earlyPrintingCardId? "FAB078" == earlyPrintingCardId? "EVR018"
#guard earlyPrintingCardId? "HER052" == earlyPrintingCardId? "EVR120"
#guard earlyPrintingCardId? "LGS083" == some ⟨"WTR_224_Y"⟩
#guard earlyPrintingCardId? "LGS098" == earlyPrintingCardId? "EVR093"

private def promoNumber (code : String) (n : Nat) : String :=
  code ++ "0" ++ toString n

#guard (List.range 24).all (fun n => (findPrinting (promoNumber "FAB" (n + 55))).isSome)
#guard (List.range 7).all (fun n => (findPrinting (promoNumber "HER" (n + 51))).isSome)
#guard (List.range 20).all (fun n => (findPrinting (promoNumber "LGS" (n + 79))).isSome)

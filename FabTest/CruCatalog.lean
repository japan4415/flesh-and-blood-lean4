module

import FabCards.EarlyPrintings
import FabCards.ThroughCru
meta import FabCards.EarlyPrintings
meta import FabCards.ThroughCru

open Fab FabCards

private def cruNumber (n : Nat) : String :=
  let number := toString n
  "CRU" ++ String.ofList (List.replicate (3 - number.length) '0') ++ number

private def findPrinting (number : String) : Option CardDef :=
  (earlyPrintingCardId? number).bind throughCruDB.find?

-- All 198 collector numbers resolve to 194 logical cards in the combined database.
#guard (List.range 198 |>.all fun n => (findPrinting (cruNumber n)).isSome)
#guard ((List.range 198).filterMap (earlyPrintingCardId? ∘ cruNumber)).eraseDups.length == 194
#guard throughCruDB.cards.length == 618
#guard earlyPrintingCardId? "CRU198" == none

-- Paired weapon illustrations and reprints preserve logical identity.
#guard earlyPrintingCardId? "CRU004" == some ⟨"CRU_004"⟩
#guard earlyPrintingCardId? "CRU005" == earlyPrintingCardId? "CRU004"
#guard earlyPrintingCardId? "CRU049" == some ⟨"WTR_078"⟩
#guard earlyPrintingCardId? "CRU050" == some ⟨"IRA_002"⟩
#guard earlyPrintingCardId? "CRU157" == some ⟨"ARC_112"⟩

-- Variable power is not a constant zero and the Ranger defense reactions are Traps.
#guard (findPrinting "CRU101").any fun card => card.front.power == none
#guard (findPrinting "CRU126").any fun card => card.front.hasSubtype .trap

-- Special editions of the same hero, weapon and equipment are still the same cards.
#guard earlyPrintingCardId? "HER000-P" == some ⟨"IRA_001"⟩
#guard earlyPrintingCardId? "HER009-P" == earlyPrintingCardId? "ARC001"
#guard earlyPrintingCardId? "HER024-P" == some ⟨"WTR_113"⟩
#guard earlyPrintingCardId? "LGS016-P" == earlyPrintingCardId? "ARC147"
#guard earlyPrintingCardId? "FAB002-P" == some ⟨"WTR_150"⟩
#guard earlyPrintingCardId? "FAB007-P" == earlyPrintingCardId? "ARC150"
#guard earlyPrintingCardId? "XXX008" == some ⟨"WTR_078"⟩
#guard (findPrinting "XXX009").any fun card => card.id == ⟨"WTR_225"⟩ && card.front.name == "Quicken"
#guard earlyPrintingCardId? "XXX009" == earlyPrintingCardId? "CRU196"

-- Early promos resolve both catalog spellings to the original card.
#guard ([ ("FAB008", "ARC_004"), ("FAB009", "ARC_041"), ("FAB010", "ARC_078"),
          ("FAB011", "ARC_116"), ("FAB012", "WTR_170_B"), ("FAB013", "WTR_171_B"),
          ("FAB014", "WTR_172_B"), ("FAB015", "WTR_191_R") ] : List (String × String)).all
  fun (promo, original) =>
    let expected : CardId := ⟨original⟩
    (throughCruDB.find? expected).isSome && earlyPrintingCardId? promo == some expected &&
      earlyPrintingCardId? (promo ++ "-P") == some expected

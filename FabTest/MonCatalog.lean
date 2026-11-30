module

import FabCards.EarlyPrintings
import FabCards.ThroughMon
meta import FabCards.EarlyPrintings
meta import FabCards.ThroughMon

open Fab FabCards

private def collectorNumber (code : String) (n : Nat) : String :=
  let digits := toString n
  code ++ String.ofList (List.replicate (3 - digits.length) '0') ++ digits

private def deckNumbers (code : String) (count : Nat) : List String :=
  (List.range count).map fun n => collectorNumber code (n + 1)

private def boosterNumbers : List String :=
  (List.range 307).map (collectorNumber "MON")

private def releaseNumbers : List String :=
  boosterNumbers ++ deckNumbers "BOL" 30 ++ deckNumbers "CHN" 30 ++
    deckNumbers "LEV" 29 ++ deckNumbers "PSM" 30

private def findPrinting (number : String) : Option CardDef :=
  (earlyPrintingCardId? number).bind throughMonDB.find?

#guard boosterNumbers.length == 307 && releaseNumbers.length == 426
#guard releaseNumbers.all fun number => (findPrinting number).isSome
#guard (releaseNumbers.filterMap earlyPrintingCardId?).eraseDups.length == 319
#guard MON.monCards.length == 313 && throughMonDB.cards.length == 931
#guard earlyPrintingCardId? "MON307" == none && earlyPrintingCardId? "LEV030" == none

-- Reprints keep their original ID. The other side of a token is a distinct logical card.
#guard earlyPrintingCardId? "MON306" == some ⟨"WTR_224_Y"⟩
#guard earlyPrintingCardId? "PSM001" == earlyPrintingCardId? "MON002"
#guard earlyPrintingCardId? "LEV005" == some ⟨"BOL_006"⟩
#guard (findPrinting "PSM001").any fun card => card.sets == [.mon, ⟨"PSM"⟩]
#guard earlyPrintingCardId? "MON104" == some ⟨"MON_104"⟩
#guard earlyPrintingCardId? "MON186" == some ⟨"MON_186"⟩
#guard (findPrinting "MON104").any fun card => card.back.isNone && card.front.keywords == [.ward 1]
#guard (findPrinting "MON186").any fun card => card.back.isNone && card.front.hasSubtype .aura

-- The release introduces keywords and dynamic printed values that need their own cases.
#guard (findPrinting "MON027").any fun card => card.front.keywords.contains .phantasm
#guard (findPrinting "MON149").any fun card => card.front.keywords.contains .bloodDebt
#guard (findPrinting "PSM007").any fun card => card.front.keywords == [.spellvoid 1]
#guard (findPrinting "MON191").any fun card => card.front.power.isNone && card.front.defense.isNone
#guard (findPrinting "MON219").any fun card => card.front.hasSubtype .demon
#guard (findPrinting "MON105").any fun card => card.front.hasSubtype .axe

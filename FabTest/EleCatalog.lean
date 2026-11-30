module

import FabCards.EarlyPrintings
import FabCards.ThroughEle
import Fab.Rules.Deck
meta import FabCards.EarlyPrintings
meta import FabCards.ThroughEle
meta import Fab.Rules.Deck

open Fab FabCards

private def number (code : String) (n : Nat) : String :=
  let digits := toString n
  code ++ String.ofList (List.replicate (3 - digits.length) '0') ++ digits

private def deckNumbers (code : String) (count : Nat) : List String :=
  (List.range count).map fun n => number code (n + 1)

private def releaseNumbers : List String :=
  (List.range 238).map (number "ELE") ++ deckNumbers "BRI" 31 ++
    deckNumbers "LXI" 30 ++ deckNumbers "OLD" 32

private def findPrinting (collector : String) : Option CardDef :=
  (earlyPrintingCardId? collector).bind throughEleDB.find?

#guard releaseNumbers.length == 331 && releaseNumbers.all fun collector => (findPrinting collector).isSome
#guard (releaseNumbers.filterMap earlyPrintingCardId?).eraseDups.length == 246
#guard ELE.eleCards.length == 236 && throughEleDB.cards.length == 1167
#guard earlyPrintingCardId? "ELE238" == none && earlyPrintingCardId? "OLD033" == none
#guard earlyPrintingCardId? "ELE212" == some ⟨"WTR_075"⟩
#guard earlyPrintingCardId? "ELE237" == some ⟨"WTR_224_Y"⟩
#guard earlyPrintingCardId? "OLD007" == some ⟨"MON_244"⟩
#guard earlyPrintingCardId? "FAB047" == earlyPrintingCardId? "ELE082"
#guard earlyPrintingCardId? "FAB054" == earlyPrintingCardId? "ELE173"
#guard earlyPrintingCardId? "HER050" == earlyPrintingCardId? "ELE062"
#guard earlyPrintingCardId? "LGS063" == earlyPrintingCardId? "ELE143"
#guard earlyPrintingCardId? "LGS078" == earlyPrintingCardId? "ELE028"
#guard earlyPrintingCardId? "XXX011" == earlyPrintingCardId? "ELE062"
#guard earlyPrintingCardId? "XXX012" == earlyPrintingCardId? "ELE063"
#guard (List.range 16).all (fun n => (findPrinting (number "LGS" (n + 63))).isSome)
#guard (List.range 8).all (fun n => (findPrinting (number "FAB" (n + 47))).isSome)
#guard (List.range 9).all (fun n => (findPrinting (number "HER" (n + 42))).isSome)
#guard (findPrinting "ELE001").any fun card => card.front.keywords.contains (.essence [.talent .earth, .talent .ice])
#guard (findPrinting "ELE005").any fun card => card.front.keywords.contains (.fusion [.talent .earth, .talent .ice] true)
#guard (findPrinting "ELE175").any fun card => card.front.keywords.contains (.channel (.talent .lightning))

private def essenceScenario : Option Bool := do
  let oldhim ← findPrinting "ELE001"
  let lexi ← findPrinting "ELE031"
  let briar ← findPrinting "ELE062"
  let probe (talent : Talent) (klass : Option ClassType := none) : CardDef :=
    { id := ⟨"simulation-essence-deck-probe"⟩
      front := { name := "Test deck entry", types := [.action]
                 supertypes := .talent talent :: klass.toList.map Supertype.class_ } }
  let accepts (hero : CardDef) (candidate : CardDef) :=
    decide (CardAllowedForHero ⟨[candidate]⟩ hero candidate.id)
  return accepts oldhim (probe .earth (some .guardian)) &&
    accepts oldhim (probe .ice) && !accepts oldhim (probe .lightning) &&
    !accepts oldhim (probe .earth (some .wizard)) &&
    accepts lexi (probe .ice) && accepts lexi (probe .lightning) && !accepts lexi (probe .earth) &&
    accepts briar (probe .earth) && accepts briar (probe .lightning) && !accepts briar (probe .ice) &&
    !oldhim.front.supertypes.contains (.talent .earth)

#guard essenceScenario == some true

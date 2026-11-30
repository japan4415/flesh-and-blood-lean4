module

import FabCards.EarlyPrintings
import FabCards.ThroughOut
import Fab.Rules.Deck
meta import FabCards.EarlyPrintings
meta import FabCards.ThroughOut
meta import Fab.Rules.Deck

open Fab FabCards

private def collector (code : String) (n : Nat) : String :=
  let digits := toString n
  code ++ String.ofList (List.replicate (3 - digits.length) '0') ++ digits

private def printing (number : String) : Option CardDef :=
  (earlyPrintingCardId? number).bind throughOutDB.find?

private def series (code : String) (first count : Nat) : List CardId :=
  (List.range count).filterMap (earlyPrintingCardId? ∘ collector code ∘ (· + first))

#guard (series "OUT" 0 239).length == 239 && (series "OUT" 0 239).eraseDups.length == 236
#guard (series "OUT" 0 239).all (fun id => (throughOutDB.find? id).isSome)
#guard OUT.outCards.length == 209 && throughOutDB.cards.length == 2046
#guard [["OUT005", "OUT006"], ["OUT007", "OUT008"], ["OUT009", "OUT010"]].all fun pair =>
  (pair.filterMap earlyPrintingCardId?).eraseDups.length == 1
#guard earlyPrintingCardId? "OUT239" == none
#guard earlyPrintingCardId? "OUT237" == some ⟨"DYN_244"⟩
#guard (printing "OUT237").any (·.status == .full)

#guard [("ARA", 29), ("AZL", 30), ("BEN", 26), ("KAT", 26), ("RIP", 30), ("UZU", 31)].all
  fun (code, count) =>
    let cards := series code 1 count
    cards.length == count && cards.all (fun id => (throughOutDB.find? id).isSome) &&
      (printing (collector code (count + 1))).isNone
#guard earlyPrintingCardId? "AZL001" == earlyPrintingCardId? "OUT090"
#guard earlyPrintingCardId? "UZU027" == some ⟨"WTR_214_B"⟩

#guard (printing "OUT095").any (·.front.hasSubtype .quiver)
#guard (printing "OUT054").any (fun card => card.front.hasSubtype .shuriken && card.front.hasSubtype .item)
#guard (printing "OUT234").any (fun card => card.front.hasSubtype .disease && card.front.hasSubtype .aura)

-- Both printed supertypes count during play. Either class qualifies for deck construction.
private def hybridEligibility : Option Bool := do
  let card ← printing "OUT000"
  let assassin ← printing "OUT003"
  let ranger ← printing "AZL001"
  let brute ← throughOutDB.find? ⟨"WTR_002"⟩
  return cardFaceMatches { supertypes := [.class_ .assassin, .class_ .ranger] } card.front &&
    decide (CardAllowedForHero throughOutDB assassin card.id) &&
    decide (CardAllowedForHero throughOutDB ranger card.id) &&
    !(decide (CardAllowedForHero throughOutDB brute card.id))

#guard hybridEligibility == some true

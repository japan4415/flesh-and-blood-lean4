module

import Fab.Rules.Deck
import FabCards.EarlyPrintings
import FabCards.ThroughHnt
meta import Fab.Rules.Deck
meta import FabCards.EarlyPrintings
meta import FabCards.ThroughHnt

open Fab FabCards

private def collector (code : String) (n : Nat) : String :=
  let digits := toString n
  code ++ String.ofList (List.replicate (3 - digits.length) '0') ++ digits

private def printing (number : String) : Option CardDef :=
  (earlyPrintingCardId? number).bind throughHntDB.find?

private def prints (code : String) (first count : Nat) : Bool :=
  (List.range count).all (fun n => (printing (collector code (first + n))).isSome) &&
    (printing (collector code (first + count))).isNone

#guard HNT.hntCards.length == 252 && throughHntDB.cards.length == 3486
#guard prints "HNT" 0 265
#guard [("ARK", 27), ("CIN", 29), ("FNG", 29), ("WOD", 34)].all fun (code, count) =>
  prints code 1 count
#guard (printing "ARK007").any (fun card => card.front.hasType .mentor &&
  card.front.keywords.contains (.specialization "Arakni"))
#guard (do
  let hero ← printing "HNT002"
  let reminder ← printing "HNT244"
  return reminder.front.hasType .placeholder && !reminder.isDeckCard &&
    !(decide (CardAllowedForHero throughHntDB hero reminder.id))) == some true

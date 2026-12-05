module

import FabCards.EarlyPrintings
import FabCards.ThroughDyn
meta import FabCards.EarlyPrintings
meta import FabCards.ThroughDyn

open Fab FabCards

private def number (code : String) (n : Nat) : String :=
  let digits := toString n
  code ++ String.ofList (List.replicate (3 - digits.length) '0') ++ digits

private def ids (code : String) (first count : Nat) : List CardId :=
  (List.range count).filterMap (earlyPrintingCardId? ∘ number code ∘ (· + first))

private def printing (collector : String) : Option CardDef :=
  (earlyPrintingCardId? collector).bind throughDynDB.find?

#guard (ids "DYN" 0 247).length == 247 && (ids "DYN" 0 247).eraseDups.length == 245
#guard (ids "DYN" 0 247).all (fun id => (throughDynDB.find? id).isSome)
#guard DYN.dynCards.length == 237 && throughDynDB.cards.length == 1849
#guard (printing "DYN092").any (fun card =>
  card.front.hasSubtype .construct && card.back.any (fun reverse => reverse.hasType .weapon &&
    reverse.hasType .equipment))
#guard (printing "DYN212").any (fun card =>
  card.front.hasSubtype .invocation && card.back.any (·.hasSubtype .angel))
#guard earlyPrintingCardId? "DYN247" == none

#guard (ids "2HP" 1 533).length == 533
#guard (ids "2HP" 1 533).all (fun id => (throughDynDB.find? id).isSome)
#guard earlyPrintingCardId? "2HP000" == none
#guard historyPack2FabledCardIds == [⟨"ELE_000"⟩, ⟨"EVR_000_B"⟩, ⟨"MON_000"⟩]
#guard historyPack2FabledCardIds.all (fun id => (throughDynDB.find? id).isSome)
#guard earlyPrintingCardId? "2HP534" == none

#guard [("1HB", 27), ("1HD", 28), ("1HK", 27), ("1HR", 26), ("1HT", 27), ("1HV", 27)].all fun (code, size) =>
  let found := ids code 1 size
  found.length == size && found.all (fun id => (throughDynDB.find? id).isSome)

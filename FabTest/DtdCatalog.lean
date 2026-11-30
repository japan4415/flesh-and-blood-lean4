module

import FabCards.EarlyPrintings
import FabCards.ThroughDtd
meta import FabCards.EarlyPrintings
meta import FabCards.ThroughDtd

open Fab FabCards

private def collector (n : Nat) : String :=
  let digits := toString n
  "DTD" ++ String.ofList (List.replicate (3 - digits.length) '0') ++ digits

private def printing (number : String) : Option CardDef :=
  (earlyPrintingCardId? number).bind throughDtdDB.find?

#guard DTD.dtdCards.length == 205 && throughDtdDB.cards.length == 2251
#guard (List.range 236).all (fun n => (printing (collector n)).isSome)
#guard (printing "DTD236").isNone
#guard (List.range 8).all fun offset =>
  (printing (collector (5 + offset))).any (fun card =>
    card.front.hasSubtype .figment && card.back.any (fun back =>
      back.hasSubtype .ally && back.hasSubtype .angel))
#guard (printing "DTD164").any (fun card =>
  card.front.hasType .demiHero && !card.front.hasSubtype .demon &&
    card.back.any (fun back => back.hasType .demiHero && back.hasSubtype .demon))
#guard earlyPrintingCardId? "DTD005" != earlyPrintingCardId? "DYN212"
#guard (printing "DTD005").any (fun card => card.back.any (·.name == "Suraya, Archangel of Erudition"))

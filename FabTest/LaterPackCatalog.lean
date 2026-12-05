module

import FabCards.EarlyPrintings
import FabCards.ThroughMpa
meta import FabCards.EarlyPrintings
meta import FabCards.ThroughMpa

open Fab FabCards

private def collector (code : String) (n : Nat) : String :=
  let digits := toString n
  code ++ String.ofList (List.replicate (3 - digits.length) '0') ++ digits

private def printing (number : String) : Option CardDef :=
  (earlyPrintingCardId? number).bind throughMpaDB.find?

private def prints (code : String) (first count : Nat) (missing : List Nat := []) : Bool :=
  (List.range count).all fun offset =>
    let n := first + offset
    (printing (collector code n)).isSome == !missing.contains n

#guard [throughSeaDB.cards.length, throughMpgDB.cards.length, throughSupDB.cards.length,
  throughPenDB.cards.length, throughOmnDB.cards.length, throughMpwDB.cards.length,
  throughIarDB.cards.length, throughMpaDB.cards.length] ==
  [3735, 3841, 4102, 4425, 4661, 4778, 5026, 5144]

#guard prints "SEA" 0 265 && prints "AGB" 1 31
#guard prints "MPG" 0 130 && prints "SMP" 1 34 && prints "BDD" 1 19 [2]
#guard prints "SUP" 0 276 && prints "PEN" 1 348 && prints "ANQ" 0 38
#guard prints "OMN" 0 251 && prints "MPW" 1 156 && prints "DDD" 1 16
#guard prints "IAR" 0 263 [158] && prints "IAR" 666 1
#guard prints "MPA" 1 157 && prints "AMO" 1 33 [30, 31, 32]

#guard (printing "IAR106").any (fun card => card.front.hasType .hero &&
  card.back.any (fun back => back.name == "Viserai, Usurper" && back.hasSubtype .demon))
#guard (printing "IAR107").any (fun card => card.isYoungHero &&
  card.back.any (fun back => back.name == "Viserai, Usurper"))
#guard earlyPrintingCardId? "IAR000" == earlyPrintingCardId? "IAR666"
#guard IAR.twoTokenPrintingCardIds.length == 2 && IAR.twoTokenPrintingCardIds.all fun id =>
  (throughMpaDB.find? id).any (fun card => card.front.hasType .token)

#guard [("MPA151", "OUT234"), ("MPA152", "OUT235"), ("MPA153", "OUT236"),
  ("MPA121", "OUT042"), ("MPA002", "AMO001")].all fun (newNumber, oldNumber) =>
  (earlyPrintingCardId? newNumber).isSome &&
    earlyPrintingCardId? newNumber == earlyPrintingCardId? oldNumber

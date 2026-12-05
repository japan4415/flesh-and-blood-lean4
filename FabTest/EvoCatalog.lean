module

import FabCards.EarlyPrintings
import FabCards.ThroughEvo
meta import FabCards.EarlyPrintings
meta import FabCards.ThroughEvo

open Fab FabCards

private def collector (code : String) (n : Nat) : String :=
  let digits := toString n
  code ++ String.ofList (List.replicate (3 - digits.length) '0') ++ digits

private def printing (number : String) : Option CardDef :=
  (earlyPrintingCardId? number).bind throughEvoDB.find?

#guard TCC.tccCards.length == 67 && throughTccDB.cards.length == 2330
#guard EVO.evoCards.length == 221 && throughEvoDB.cards.length == 2551
#guard (List.range 108).all (fun n => (printing (collector "TCC" (n + 1))).isSome)
#guard (List.range 251).all (fun n => (printing (collector "EVO" n)).isSome)
#guard (printing "TCC000").isNone && (printing "TCC109").isNone && (printing "EVO251").isNone
#guard earlyPrintingCardId? "TCC016" == earlyPrintingCardId? "EVO216"
#guard (printing "EVO010").any (fun card => card.front.hasSubtype .construct &&
  card.back.any (fun back => back.hasType .demiHero && back.hasType .equipment && back.hasSubtype .evo))
#guard (printing "EVO143").any (fun card => card.front.xCostFactor == 3)

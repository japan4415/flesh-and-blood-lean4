module

import FabCards.EarlyPrintings
import FabCards.ThroughHvy
meta import FabCards.EarlyPrintings
meta import FabCards.ThroughHvy

open Fab FabCards

private def collector (code : String) (n : Nat) : String :=
  let digits := toString n
  code ++ String.ofList (List.replicate (3 - digits.length) '0') ++ digits

private def printing (number : String) : Option CardDef :=
  (earlyPrintingCardId? number).bind throughHvyDB.find?

#guard HVY.hvyCards.length == 220 && throughHvyDB.cards.length == 2759
#guard (List.range 255).all fun n => (printing (collector "HVY" n)).isSome
#guard [("BET", 30), ("KSI", 30), ("KYO", 29), ("OLA", 30), ("RHI", 29), ("VIC", 30)].all fun (code, count) =>
  (List.range count).all (fun n => (printing (collector code (n + 1))).isSome) &&
    (printing (collector code (count + 1))).isNone
#guard earlyPrintingCardId? "HVY255" == none
#guard HVY.perforatedTokenCardIds == [⟨"HVY_240"⟩, ⟨"TCC_105"⟩, ⟨"TCC_107"⟩, ⟨"DYN_243"⟩]
#guard HVY.perforatedTokenCardIds.all (fun id =>
  (throughHvyDB.find? id).any (·.front.hasType .token))

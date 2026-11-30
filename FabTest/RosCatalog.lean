module

import Fab.Rules.Deck
import FabCards.EarlyPrintings
import FabCards.ThroughRos
meta import Fab.Rules.Deck
meta import FabCards.EarlyPrintings
meta import FabCards.ThroughRos

open Fab FabCards

private def collector (code : String) (n : Nat) : String :=
  let digits := toString n
  code ++ String.ofList (List.replicate (3 - digits.length) '0') ++ digits

private def printing (number : String) : Option CardDef :=
  (earlyPrintingCardId? number).bind throughRosDB.find?

private def prints (code : String) (first count : Nat) : Bool :=
  (List.range count).all (fun n => (printing (collector code (first + n))).isSome) &&
    (printing (collector code (first + count))).isNone

#guard FST.firstStrikeCards.length == 35 && throughFstDB.cards.length == 3008
#guard prints "AUR" 1 29 && prints "TER" 1 30
#guard ROS.rosCards.length == 214 && throughRosDB.cards.length == 3222
#guard prints "ROS" 0 257
#guard [("AUA", 29), ("FLR", 29), ("OSC", 29), ("VER", 28)].all fun (code, count) =>
  prints code 1 count
#guard ROS.perforatedTokenCardIds.length == 3 &&
  ROS.perforatedTokenCardIds.all fun id =>
    (throughRosDB.find? id).any (fun card => card.front.hasType .token)

private def splitCards : List CardDef := ROS.rosCards.filter (·.splitRight.isSome)

#guard splitCards.length == 9 && splitCards.all fun card =>
  card.front.keywords.contains .meld && card.splitRight.any (fun right =>
    (right.cost.map (·.resources)) == (card.front.cost.map (·.resources)) &&
      right.pitch == card.front.pitch && right.defense.isNone)

-- Thistle Bloom // Life is a Runeblade Action and Earth Instant outside the stack (CR 9.2.2a).
#guard (do
  let card ← printing "ROS005"
  let florian ← printing "ROS002"
  let verdance ← printing "ROS014"
  let chane ← throughRosDB.find? ⟨"MON_154"⟩
  return decide (CardAllowedForHero throughRosDB florian card.id) &&
    !(decide (CardAllowedForHero throughRosDB verdance card.id)) &&
    !(decide (CardAllowedForHero throughRosDB chane card.id))) == some true

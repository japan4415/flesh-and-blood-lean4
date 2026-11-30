module

import FabCards.HistoryPack1
import FabCards.ThroughEvr
meta import FabCards.HistoryPack1
meta import FabCards.ThroughEvr

open Fab FabCards

private def collector (n : Nat) : String :=
  let digits := toString n
  "1HP" ++ String.ofList (List.replicate (3 - digits.length) '0') ++ digits

private def ids : List CardId :=
  (List.range 427).filterMap (historyPack1CardId? ∘ collector ∘ (· + 1))

#guard ids.length == 427 && ids.eraseDups.length == 423
#guard ids.all (fun id => (throughEvrDB.find? id).isSome)
#guard historyPack1CardId? "1HP000" == none
#guard historyPack1FabledCardIds == [⟨"WTR_000_B"⟩, ⟨"ARC_000_B"⟩, ⟨"CRU_000_B"⟩]
#guard historyPack1FabledCardIds.all (fun id => (throughEvrDB.find? id).isSome)
#guard historyPack1CardId? "1HP428" == none

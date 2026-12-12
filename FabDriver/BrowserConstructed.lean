module

import FabDriver.Constructed
public import FabDriver.BrowserDuel

public section

namespace FabDriver

open Fab

private def rules : UInt32 → Option (GameConfig × CardDB)
  | 0 => constructedRules? "silver_age"
  | 1 => constructedRules? "classic_constructed"
  | _ => none

private def parseDeck (config : GameConfig) (db : CardDB) (input : String) : Except String DeckList := do
  let hero :: cards := input.splitOn " " | throw "ヒーローを指定してください。"
  if hero.isEmpty then throw "ヒーローを指定してください。"
  validateConstructedDeck config db ⟨hero⟩ (cards.map CardId.mk)

/-- Validate a space-separated hero ID and pool IDs. Format 0 is Silver Age and 1 is CC. -/
@[export fab_constructed_validate]
def browserConstructedValidate (format : UInt32) (input : String) : String :=
  match rules format with
  | none => "対戦フォーマットを確認してください。"
  | some (config, db) =>
    match parseDeck config db input with
    | .ok _ => ""
    | .error reason => reason

/-- Start a duel from two validated card-pools in the selected constructed format. -/
@[export fab_constructed_start]
def browserConstructedStart (format : UInt32) (first second : String) (seed : UInt32) :
    Option BrowserDuel := do
  let (config, db) ← rules format
  let a ← (parseDeck config db first).toOption
  let b ← (parseDeck config db second).toOption
  startConstructedBrowserDuel config db a b seed

/-- Apply an action from the requesting constructed duel seat's view. -/
@[export fab_constructed_move]
def browserConstructedMove := browserDuelMove

/-- Encode the board and legal actions visible to the requesting constructed duel seat. -/
@[export fab_constructed_view]
def browserConstructedView := browserDuelView

end FabDriver

end

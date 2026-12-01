module

import FabCards.SilverAge
import FabCards.ThroughMpa
import FabCards.ASR
public import FabDriver.BrowserDuel

public section

namespace FabDriver

open Fab

private def config : GameConfig :=
  .silverAgeDuel FabCards.silverAgeEligible FabCards.silverAgeBans

private def database : CardDB :=
  ⟨FabCards.ASR.cards ++ FabCards.throughMpaDB.cards⟩

private def parseDeck (input : String) : Except String DeckList := do
  let hero :: cards := input.splitOn " " | throw "ヒーローを指定してください。"
  if hero.isEmpty || cards.length > 55 then
    throw "ヒーローとは別に、カードプールは55枚までです。"
  let db := database
  let heroId : CardId := ⟨hero⟩
  let pool : List CardId := cards.map CardId.mk
  let some heroDef := db.find? heroId | throw s!"未対応のヒーローです（{hero}）。"
  if !heroDef.isYoungHero then throw "若者ヒーローを指定してください。"
  for cid in heroId :: pool do
    let some card := db.find? cid | throw s!"未対応のカードです（{cid.val}）。"
    if card.status != .full then
      throw s!"カードの効果が未実装です（{card.front.name}）。"
    if !config.silverAgeEligible.contains card.uniqueKey then
      throw s!"Silver Ageの対象レアリティではありません（{card.front.name}）。"
    if !decide (NoBannedCards db config.banList [cid]) then
      throw s!"Silver Ageの禁止カードです（{card.front.name}）。"
  for cid in pool do
    if !decide (CardAllowedForHero db heroDef cid) then
      let name := ((db.find? cid).map (·.front.name)).getD cid.val
      throw s!"このヒーローでは使用できません（{name}）。"
  if !decide (LegendaryLimitOk db pool) then throw "Legendaryのカードは1枚までです。"
  if !decide (CopyLimitOk db 2 pool) then
    throw "同じ名前・ピッチのカードは2枚までです。"
  let deck : DeckList := ⟨heroId, pool⟩
  if !deckLegalForConfig config db deck then
    throw "デッキに入れられるカードを40枚以上登録してください。"
  return deck

/-- Validate a space-separated hero ID and pool IDs. The empty string means success. -/
@[export fab_silver_validate]
def browserSilverValidate (input : String) : String :=
  match parseDeck input with
  | .ok _ => ""
  | .error reason => reason

/-- Start a Silver Age duel from two validated registered card-pools. -/
@[export fab_silver_start]
def browserSilverStart (first second : String) (seed : UInt32) : Option BrowserDuel := do
  let a ← (parseDeck first).toOption
  let b ← (parseDeck second).toOption
  startConstructedBrowserDuel config database a b seed

/-- Apply an action from the active player's latest Silver Age view. -/
@[export fab_silver_move]
def browserSilverMove := browserDuelMove

/-- Encode the board and legal moves visible to the requesting Silver Age seat. -/
@[export fab_silver_view]
def browserSilverView := browserDuelView

end FabDriver

end

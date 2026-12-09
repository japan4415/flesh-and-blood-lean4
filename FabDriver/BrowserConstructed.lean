module

import FabCards.ClassicConstructed
import FabCards.SilverAge
import FabCards.ThroughArmory
public import FabDriver.BrowserDuel

public section

namespace FabDriver

open Fab

private def rules : UInt32 → Option (GameConfig × CardDB)
  | 0 => some (.silverAgeDuel FabCards.silverAgeEligible FabCards.silverAgeBans, FabCards.throughArmoryDB)
  | 1 => some (.ccDuel .coreOnly FabCards.classicConstructedBans, FabCards.throughMpaDB)
  | _ => none

private def parseDeck (config : GameConfig) (db : CardDB) (input : String) : Except String DeckList := do
  let hero :: cards := input.splitOn " " | throw "ヒーローを指定してください。"
  if hero.isEmpty then throw "ヒーローを指定してください。"
  let spec := config.format.spec
  let maxPool := spec.maxCardPool.getD 0
  if cards.length > maxPool then
    throw s!"ヒーローとは別に、カードプールは{maxPool}枚までです。"
  let heroId : CardId := ⟨hero⟩
  let pool := cards.map CardId.mk
  let some heroDef := db.find? heroId | throw s!"未対応のヒーローです（{hero}）。"
  if spec.requiresAdultHero then
    if !heroDef.isAdultHero then throw "成人ヒーローを指定してください。"
  else if !heroDef.isYoungHero then throw "若者ヒーローを指定してください。"
  if config.banList.livingLegendHeroes.contains heroDef.front.name then
    throw s!"Living Legendに到達したヒーローです（{heroDef.front.name}）。"
  let mut deckCards := 0
  for cid in heroId :: pool do
    let some card := db.find? cid | throw s!"未対応のカードです（{cid.val}）。"
    if card.status == .todo then
      throw s!"カードの効果が未実装です（{card.front.name}）。"
    if config.format == .silverAge && !config.silverAgeEligible.contains card.uniqueKey then
      throw s!"Silver Ageの対象レアリティではありません（{card.front.name}）。"
    if !decide (NoBannedCards db config.banList [cid]) then
      let format := if config.format == .silverAge then "Silver Age" else "Classic Constructed"
      throw s!"{format}の禁止カードです（{card.front.name}）。"
    if cid != heroId && (!decide (CardAllowedForHero db heroDef cid) ||
        card.front.hasType .macro || card.front.hasType .event) then
      throw s!"このヒーローでは使用できません（{card.front.name}）。"
    if card.isDeckCard then deckCards := deckCards + 1
  if !decide (LegendaryLimitOk db pool) then throw "Legendaryのカードは1枚までです。"
  let maxCopies := spec.maxCopies.getD 0
  if !decide (CopyLimitOk db maxCopies pool (some heroDef)) then
    throw s!"同じ名前・ピッチのカードは{maxCopies}枚までです。"
  let minDeck := match spec.deckSize with | .exact n | .atLeast n => n
  if deckCards < minDeck then throw s!"デッキに入れられるカードを{minDeck}枚以上登録してください。"
  let deck : DeckList := ⟨heroId, pool⟩
  if !deckLegalForConfig config db deck then throw "カードプールの構成を確認してください。"
  return deck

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

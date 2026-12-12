module

public import Fab
import FabCards.ClassicConstructed
import FabCards.SilverAge
import FabCards.ThroughArmory

public section

namespace FabDriver

open Fab

/-- Full constructed catalogs and registration rules for both the browser and native clients. -/
def constructedRules? : String → Option (GameConfig × CardDB)
  | "silver_age" =>
    some (.silverAgeDuel FabCards.silverAgeEligible FabCards.silverAgeBans, FabCards.throughArmoryDB)
  | "classic_constructed" =>
    some (.ccDuel .coreOnly FabCards.classicConstructedBans, FabCards.throughArmoryDB)
  | _ => none

/-- Validate a registered pool before any match-specific catalog pruning. -/
def validateConstructedDeck (config : GameConfig) (db : CardDB) (heroId : CardId)
    (pool : List CardId) : Except String DeckList := do
  let spec := config.format.spec
  let maxPool := spec.maxCardPool.getD 0
  if pool.length > maxPool then
    throw s!"ヒーローとは別に、カードプールは{maxPool}枚までです。"
  let some heroDef := db.find? heroId | throw s!"未対応のヒーローです（{heroId.val}）。"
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

end FabDriver

end

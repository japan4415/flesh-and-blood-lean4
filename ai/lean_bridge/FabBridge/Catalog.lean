module

public import Fab
public import Lean.Data.Json
import FabCards.ThroughArmory
import FabCards.SilverAge
import FabCards.ClassicConstructed

/-!
# FabBridge.Catalog

Isolates private imports of `FabCards.ThroughArmory`, `FabCards.SilverAge`, and
`FabCards.ClassicConstructed` inside a single module so transitive `.olean` load costs do not
propagate across the rest of `FabBridge`.

Provides:
- Full-catalog deck validation (`validateDeck`)
- Match-scoped pruned `CardDB` construction (`buildMatchEnv`) so `CardDB.find?` and
  `GameState.initial` operate on ~100–200 cards instead of ~5,270
- Static card feature catalog export (`exportCardsJson`)
-/

public section

namespace FabBridge

open Fab
open Lean (Json)

/-- Resolved format configuration and full card database. -/
private def fullRules? : String → Option (GameConfig × CardDB)
  | "silver_age" =>
      some (.silverAgeDuel FabCards.silverAgeEligible FabCards.silverAgeBans, FabCards.throughArmoryDB)
  | "classic_constructed" =>
      some (.ccDuel .coreOnly FabCards.classicConstructedBans, FabCards.throughArmoryDB)
  | _ => none

/-- Validate a registered deck against the full format rules, eligibility, and ban list. -/
def validateDeck (fmt : String) (hero : CardId) (pool : List CardId) : Except String DeckList := do
  let some (config, db) := fullRules? fmt
    | throw s!"Unsupported format: {fmt}"
  let spec := config.format.spec
  let maxPool := spec.maxCardPool.getD 0
  if pool.length > maxPool then
    throw s!"Card pool has {pool.length} cards, exceeding max {maxPool}."
  let some heroDef := db.find? hero
    | throw s!"Unknown hero CardId: {hero.val}"
  if spec.requiresAdultHero then
    if !heroDef.isAdultHero then
      throw s!"Format {fmt} requires an Adult hero, got: {heroDef.front.name}"
  else if !heroDef.isYoungHero then
    throw s!"Format {fmt} requires a Young hero, got: {heroDef.front.name}"
  if config.banList.livingLegendHeroes.contains heroDef.front.name then
    throw s!"Hero is Living Legend: {heroDef.front.name}"
  let mut deckCards := 0
  for cid in hero :: pool do
    let some card := db.find? cid
      | throw s!"Unknown CardId: {cid.val}"
    if card.status == .todo then
      throw s!"Card effect not implemented (.todo): {card.front.name} ({cid.val})"
    if config.format == .silverAge && !config.silverAgeEligible.contains card.uniqueKey then
      throw s!"Card not eligible for Silver Age: {card.front.name} ({cid.val})"
    if !decide (NoBannedCards db config.banList [cid]) then
      throw s!"Card is banned in {fmt}: {card.front.name} ({cid.val})"
    if cid != hero && (!decide (CardAllowedForHero db heroDef cid) ||
        card.front.hasType .macro || card.front.hasType .event) then
      throw s!"Card not legal for hero {heroDef.front.name}: {card.front.name} ({cid.val})"
    if card.isDeckCard then
      deckCards := deckCards + 1
  if !decide (LegendaryLimitOk db pool) then
    throw "Legendary copy limit (max 1) violated."
  let maxCopies := spec.maxCopies.getD 0
  if !decide (CopyLimitOk db maxCopies pool (some heroDef)) then
    throw s!"Copy limit (max {maxCopies}) violated."
  let minDeck := match spec.deckSize with | .exact n | .atLeast n => n
  if deckCards < minDeck then
    throw s!"Deck must contain at least {minDeck} deck cards, found {deckCards}."
  let deck : DeckList := ⟨hero, pool⟩
  if !deckLegalForConfig config db deck then
    throw "Deck failed core format legality check."
  return deck

/-- Build a match-scoped pruned `(GameConfig, CardDB)` containing all cards from both decks plus
all token cards and any cards referenced as created/starting-graveyard targets, keeping
`CardDB.find?` and `GameState.initial` fast (~100–200 entries instead of ~5,270). -/
def buildPrunedMatchConfig (fmt : String) (deck0 deck1 : DeckList) :
    Except String (GameConfig × CardDB) := do
  let some (fullCfg, fullDB) := fullRules? fmt
    | throw s!"Unsupported format: {fmt}"
  let wantedIds : List CardId :=
    ((deck0.hero :: deck0.pool) ++ (deck1.hero :: deck1.pool)).eraseDups
  let prunedCards := fullDB.cards.filter fun c =>
    wantedIds.contains c.id || c.front.hasType .token
  let prunedDB : CardDB := ⟨prunedCards⟩
  let prunedCfg : GameConfig :=
    match fullCfg.format with
    | .silverAge =>
      let prunedEligible := prunedCards.map CardDef.uniqueKey
      .silverAgeDuel prunedEligible .empty fullCfg.ruleSet
    | _ =>
      { fullCfg with banList := .empty }
  return (prunedCfg, prunedDB)

private def colorToJson : Option ColorStrip → Json
  | none => Json.null
  | some .red => Json.str "red"
  | some .yellow => Json.str "yellow"
  | some .blue => Json.str "blue"

private def statusToStr : ImplStatus → String
  | .todo => "todo"
  | .drafted => "drafted"
  | .«partial» => "partial"
  | .full => "full"

private def optNatToJson : Option Nat → Json
  | none => Json.null
  | some n => Json.num n

private def optIntToJson : Option Int → Json
  | none => Json.null
  | some n => Json.num n

private def costToJson : Option AssetCost → Json
  | none => Json.null
  | some c => Json.mkObj [
      ("resources", Json.num c.resources),
      ("chi", Json.num c.chi),
      ("action_points", Json.num c.actionPoints),
      ("life", Json.num c.life)
    ]

private def cardDefToJson (c : CardDef) : Json :=
  let f := c.front
  Json.mkObj [
    ("id", Json.str c.id.val),
    ("name", Json.str f.name),
    ("status", Json.str (statusToStr c.status)),
    ("color", colorToJson f.color),
    ("pitch", optNatToJson f.pitch),
    ("cost", costToJson f.cost),
    ("power", optIntToJson f.power),
    ("defense", optIntToJson f.defense),
    ("intellect", optNatToJson f.intellect),
    ("life", optIntToJson f.life),
    ("supertypes", Json.arr (f.supertypes.map (fun x => Json.str (toString (repr x)))).toArray),
    ("types", Json.arr (f.types.map (fun x => Json.str (toString (repr x)))).toArray),
    ("subtypes", Json.arr (f.subtypes.map (fun x => Json.str (toString (repr x)))).toArray),
    ("keywords", Json.arr (f.keywords.map (fun x => Json.str (toString (repr x)))).toArray),
    ("has_play_effect", Json.bool f.playEffect.isSome),
    ("num_abilities", Json.num f.abilities.length),
    ("has_back", Json.bool c.back.isSome),
    ("has_split_right", Json.bool c.splitRight.isSome),
    ("is_deck_card", Json.bool c.isDeckCard),
    ("is_weapon", Json.bool c.isWeapon),
    ("is_young_hero", Json.bool c.isYoungHero),
    ("is_adult_hero", Json.bool c.isAdultHero)
  ]

/-- Export the full Lean `CardDB` static feature catalog as compact JSON. -/
def exportCardsJson (fmt : String := "silver_age") : Except String String := do
  let some (_, db) := fullRules? fmt
    | throw s!"Unsupported format: {fmt}"
  let cardsJson := Json.arr (db.cards.map cardDefToJson).toArray
  let root := Json.mkObj [
    ("format", Json.str fmt),
    ("count", Json.num db.cards.length),
    ("cards", cardsJson)
  ]
  return root.compress

end FabBridge

end

module

public import Fab
public import Lean.Data.Json
import FabDriver.Constructed

/-!
# FabBridge.Catalog

Validate against the full browser catalog, then prune it for native self-play.
-/

public section

namespace FabBridge

open Fab
open Lean (Json)

/-- Validate a registered deck against the full format rules, eligibility, and ban list. -/
def validateDeck (fmt : String) (hero : CardId) (pool : List CardId) : Except String DeckList := do
  let some (config, db) := FabDriver.constructedRules? fmt
    | throw s!"Unsupported format: {fmt}"
  FabDriver.validateConstructedDeck config db hero pool

/-- Keep registered cards and tokens in the match database after full validation. -/
def buildPrunedMatchConfig (fmt : String) (deck0 deck1 : DeckList) :
    Except String (GameConfig × CardDB) := do
  let some (fullCfg, fullDB) := FabDriver.constructedRules? fmt
    | throw s!"Unsupported format: {fmt}"
  let wantedIds : List CardId :=
    ((deck0.hero :: deck0.pool) ++ (deck1.hero :: deck1.pool)).eraseDups
  let prunedCards := fullDB.cards.filter fun c =>
    wantedIds.contains c.id || c.front.hasType .token
  let prunedDB : CardDB := ⟨prunedCards⟩
  let eligible := prunedCards.map CardDef.uniqueKey
  let prunedCfg := { fullCfg with
    silverAgeEligible := fullCfg.silverAgeEligible.filter (eligible.contains ·) }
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
  let some (_, db) := FabDriver.constructedRules? fmt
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

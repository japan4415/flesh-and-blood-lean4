module

import FabDriver.BrowserSilverAge
meta import FabDriver.BrowserSilverAge

open Fab FabDriver

private def mainCards : List String :=
  ["WTR_048_R", "WTR_050_B", "WTR_051_R", "WTR_052_Y", "WTR_053_B", "WTR_054_R", "WTR_056_B",
   "WTR_057_R", "WTR_059_B", "WTR_060_R", "WTR_062_B", "WTR_063_R", "WTR_064_Y", "WTR_065_B",
   "WTR_066_R", "WTR_068_B", "WTR_167_R", "WTR_178_B", "WTR_191_R", "WTR_208_B"].flatMap
    (List.replicate 2)

private def registered (hero : String) (extra : List String := []) : String :=
  String.intercalate " " ([hero, "WTR_040", "WTR_155"] ++ mainCards ++ extra)

private def latestGenericCards : List String :=
  ["IAR_230_R", "IAR_231_R", "IAR_233_R", "IAR_234_Y", "IAR_235_B", "IAR_239_R", "IAR_240_Y",
   "IAR_241_B", "MPA_147_R", "MPA_148_Y", "MPA_149_B", "WTR_167_R", "WTR_168_Y", "WTR_169_B",
   "WTR_176_R", "WTR_177_Y", "WTR_178_B", "WTR_179_R", "WTR_180_Y", "WTR_181_B"].flatMap
    (List.replicate 2)

private def registeredLatest (hero : String) (extra : List String := []) : String :=
  String.intercalate " " (hero :: latestGenericCards ++ extra)

#guard Format.silverAge.spec.maxCardPool == some 55
#guard Format.silverAge.spec.maxCopies == some 2
#guard Format.silverAge.spec.deckSize == .exact 40

#guard browserSilverValidate (registered "WTR_039") == ""
#guard browserSilverValidate (registered "WTR_039" ["IAR_230_R", "MPA_147_R", "AOL_006"]) == ""
#guard browserSilverValidate (registeredLatest "MPA_003" ["MPA_137"]) == ""
#guard browserSilverValidate (registeredLatest "HER_117") == ""
#guard browserSilverValidate (registered "WTR_038") != ""
#guard browserSilverValidate (registered "WTR_039" ["WTR_000_B"]) != ""
#guard browserSilverValidate (registered "WTR_039" ["MPA_132"]) != ""
#guard browserSilverValidate (registered "WTR_039" ["WTR_215_R"]) != ""
#guard browserSilverValidate (registered "WTR_039" ["ROS_223_R"]) != ""
#guard browserSilverValidate (registered "WTR_039" ["LSS_002_Y"]) != ""
#guard browserSilverValidate (registered "WTR_039" ["WTR_048_R"]) != ""
#guard browserSilverValidate (registered "WTR_039" ["WTR_115"]) != ""
#guard browserSilverValidate (registered "WTR_039" (List.replicate 14 "WTR_224_Y")) != ""
#guard browserSilverValidate
  (String.intercalate " " ("WTR_039" :: mainCards.drop 1)) != ""

private def act (duel : BrowserDuel) (seat : Nat) (accept : ActionKind → Bool) :
    Option BrowserDuel := do
  let actions := legalActionsFor ⟨seat⟩ duel.game
  let i ← actions.findIdx? (accept ∘ Action.kind)
  browserSilverMove duel (UInt32.ofNat seat) (UInt32.ofNat i)

private def fill (duel : BrowserDuel) (seat : Nat) : Option BrowserDuel :=
  let count := (legalActionsFor ⟨seat⟩ duel.game).length
  browserSilverMove duel (UInt32.ofNat seat) (UInt32.ofNat count)

private def duelSmoke : Option Bool := do
  let deck := registered "WTR_039" ["WTR_209_R", "IAR_230_R", "MPA_147_R", "AOL_006"]
  let duel ← browserSilverStart deck deck 123
  let chosen ← act duel 0 (fun | .pickFirstPlayer ⟨0⟩ => true | _ => false) <|>
    act duel 1 (fun | .pickFirstPlayer ⟨0⟩ => true | _ => false)
  let first ← fill chosen 0
  let firstSize := (first.game.zone (.player ⟨0⟩ .deck)).length
  let cannotAdd := (legalActionsFor ⟨0⟩ first.game).all fun action =>
    match action.kind with | .loadoutToDeck _ => false | _ => true
  let first ← act first 0 (· == .loadoutDone)
  let second ← fill first 1
  let game ← act second 1 (· == .loadoutDone)
  return firstSize == 40 && cannotAdd &&
    game.game.config.format == .silverAge &&
    (game.game.zone (.player ⟨0⟩ .hand)).length == 4 &&
    (game.game.zone (.player ⟨1⟩ .hand)).length == 4

#guard duelSmoke == some true

module

import FabDriver.BrowserSilverAge
meta import FabDriver.BrowserSilverAge
import FabCards.PEN
meta import FabCards.PEN
import FabCards.WTR
meta import FabCards.WTR

open Fab FabDriver

private def mainCards : List String :=
  ["WTR_048_R", "WTR_050_B", "WTR_051_R", "WTR_052_Y", "WTR_053_B", "WTR_054_R", "WTR_056_B",
   "WTR_057_R", "WTR_059_B", "WTR_060_R", "WTR_062_B", "WTR_063_R", "WTR_064_Y", "WTR_065_B",
   "WTR_066_R", "WTR_068_B", "WTR_167_R", "WTR_178_B", "WTR_191_R", "WTR_208_B"].flatMap
    (List.replicate 2)

private def registered (hero : String) (extra : List String := []) : String :=
  String.intercalate " " ([hero, "WTR_040", "WTR_155"] ++ mainCards ++ extra)

#guard Format.silverAge.spec.maxCardPool == some 55
#guard Format.silverAge.spec.maxCopies == some 2
#guard Format.silverAge.spec.deckSize == .exact 40

#guard browserSilverValidate (registered "WTR_039") == ""
#guard browserSilverValidate (registered "WTR_038") != ""
#guard browserSilverValidate (registered "WTR_039" ["WTR_000_B"]) != ""
#guard browserSilverValidate (registered "WTR_039" ["WTR_215_R"]) != ""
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
  let deck := registered "WTR_039" ["WTR_209_R"]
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

-- Canonical IDs for the original FaBrary printing numbers in data/decks/aurora-silver-age.txt.
private def auroraPool : String := String.intercalate " " [
  "AUR_001 PEN_096 RVD_004 ROS_072 AUR_002 SEA_183",
  "ELE_073_R ELE_073_R ROS_012_R ROS_012_R OMN_187_R ROS_110_R ROS_110_R ELE_100_R ELE_100_R",
  "ROS_089_R ROS_089_R OMN_152_R OMN_152_R SEA_201_R ELE_189_R ELE_189_R WTR_218_R WTR_218_R",
  "OMN_065_R OMN_065_R OMN_083_R OMN_083_R ARC_191_R ARC_191_R OMN_068_R OMN_068_R WTR_191_R WTR_191_R",
  "ROS_101_R ROS_101_R WTR_167_R WTR_167_R AUR_012_R AUR_012_R OMN_056_R OMN_077_R OMN_077_R",
  "OMN_079_B PEN_237_B PEN_237_B ROS_231_R ROS_231_R PEN_246_R PEN_246_R OMN_151_R OMN_151_R OMN_079_B ARC_079" ]

-- Canonical IDs for data/decks/ira-silver-age.txt, including all 48 starting-deck candidates.
private def iraPool : String := String.intercalate " " [
  "IRA_001 HNT_216 TCC_080 PEN_031 IRA_002 PEN_030 TCC_082 DYN_046",
  "ROS_231_R ROS_231_R MST_164_R MST_164_R TCC_083_R TCC_083_R DYN_053_R DYN_053_R SUP_221_R SUP_221_R",
  "IRA_007_R IRA_007_R CRU_065_B CRU_065_B TCC_086_R TCC_086_R OUT_189_R OUT_189_R SEA_241_R",
  "DYN_056_R DYN_056_R DYN_058_B DYN_058_B WTR_209_R CRU_189_R CRU_189_R WTR_191_R WTR_191_R",
  "ASR_012_R ASR_012_R ASR_022_B ASR_022_B SEA_226_R SEA_226_R SEA_227_Y SEA_227_Y SEA_228_B SEA_228_B",
  "MST_185_R MST_185_R TCC_098_Y TCC_098_Y PEN_036_B PEN_036_B ASR_026_B ASR_026_B DYN_061_B DYN_061_B" ]

private def equip (duel : BrowserDuel) (seat : Nat) (card : String) : Option BrowserDuel :=
  act duel seat fun
    | .loadoutEquip id => (duel.game.cardDefOf? id).any (·.id.val == card)
    | _ => false

private def passToIra : Nat → BrowserDuel → Option BrowserDuel
  | 0, _ => none
  | fuel + 1, duel => do
    if duel.game.active == some ⟨1⟩ then return duel
    let pass : ActionKind → Bool := fun
      | .pass | .defendDone | .arsenalSkip | .pitchReturnPick _ => true
      | _ => false
    let next ← act duel 0 pass <|> act duel 1 pass
    passToIra fuel next

private def reachBlock : Nat → BrowserDuel → Option BrowserDuel
  | 0, _ => none
  | fuel + 1, duel => do
    if duel.game.pending.head? == some (.defendPick ⟨1⟩) then return duel
    let next ← act duel 0 (· == .pass) <|> act duel 1 (· == .pass)
    reachBlock fuel next

private def projectsBlock (duel : BrowserDuel) : Option Bool := do
  let duel ← reachBlock 8 duel
  let duel ← act duel 1 fun | .defendCard _ => true | _ => false
  let link ← duel.game.combat.bind CombatChain.activeLink?
  let attack ← link.attack
  let source ← link.attackSource
  let [block] := link.defending | none
  let row := s!"l\t{link.linkId.n}\t0\t1\t{attack.n}\t{source.n}\t{block.n}"
  return attack != source && block != attack && block != source &&
    [0, 1].all fun seat => ((browserSilverView duel seat).splitOn "\n").contains row

private def auroraIraDuel : Option Bool := do
  let duel ← browserSilverStart auroraPool iraPool 123
  let first : ActionKind → Bool := fun | .pickFirstPlayer ⟨0⟩ => true | _ => false
  let duel ← act duel 0 first <|> act duel 1 first
  let duel ← ["AUR_002", "ROS_072", "RVD_004", "SEA_183", "PEN_096"].foldlM (equip · 0) duel
  let duel ← fill duel 0
  let duel ← act duel 0 (· == .loadoutDone)
  let duel ← ["IRA_002", "PEN_030", "DYN_046", "PEN_031", "TCC_082"].foldlM (equip · 1) duel
  let chooseSideboard : ActionKind → Bool := fun
    | .loadoutToDeck id => (duel.game.cardDefOf? id).any (·.id.val == "ASR_026_B")
    | _ => false
  let duel ← act duel 1 chooseSideboard
  let duel ← fill duel 1
  let duel ← act duel 1 (· == .loadoutDone)
  let openingHands := (duel.game.zone (.player ⟨0⟩ .hand)).length == 4 &&
    (duel.game.zone (.player ⟨1⟩ .hand)).length == 4
  let deckSizes := (duel.game.zone (.player ⟨0⟩ .deck)).length == 36 &&
    (duel.game.zone (.player ⟨1⟩ .deck)).length == 36
  let iraLife := duel.game.lifeOf ⟨1⟩
  let attack : ActionKind → Bool := fun | .attackWeapon _ => true | _ => false
  let duel ← act duel 0 attack
  let duel ← act duel 0 fun | .pitchCard _ => true | _ => false
  let blockProjected ← projectsBlock duel
  let duel ← passToIra 30 duel
  let weaponHit := decide (duel.game.lifeOf ⟨1⟩ < iraLife)
  let _ ← act duel 1 attack
  return openingHands && deckSizes && weaponHit && blockProjected

#guard browserSilverValidate auroraPool == ""
#guard browserSilverValidate iraPool == ""
#guard auroraIraDuel == some true

private def temporaryItemControl : Option Bool := do
  let first : PlayerId := ⟨0⟩
  let second : PlayerId := ⟨1⟩
  let card := FabCards.WTR.WTR_172_B
  let board : GameState := { config := {}, cards := ⟨[card]⟩, phase := .actionPhase }
  let (board, item) ← addObject (board.setLife first 20) (.player second .permanent)
    { kind := .card ⟨0⟩ card.id, owner := second, controller := second, timestamp := ⟨0⟩ }
  let source : ObjId := ⟨17⟩
  let steal := Prim.stealPermanentForActionPhase (.seated second) { subtypes := [.item] }
  let [Frame.chooseModal _ _ _ _ [Effect.prim chosen] _] := (execPrim board first source [] steal).2.2
    | none
  let (board, events, _) := execPrim board first source [] chosen
  let restored := board.expireEffects .thisActionPhase
  return (board.characteristics item).any (·.controller == first) &&
    (board.obj? item).any (·.owner == second) &&
    (restored.characteristics item).any (·.controller == second) &&
    events == [.changedControl item second first]

private def returnBorrowedAura : Option Bool := do
  let controller : PlayerId := ⟨0⟩
  let owner : PlayerId := ⟨1⟩
  let card := FabCards.PEN.PEN_237_B
  let board : GameState := { config := {}, cards := ⟨[card]⟩ }
  let (board, aura) ← addObject board (.player controller .permanent)
    { kind := .card ⟨0⟩ card.id, owner, controller, timestamp := ⟨0⟩ }
  let returnAura := Prim.returnControlledPermanentToHand { subtypes := [.aura] }
  let [Frame.chooseModal _ _ _ _ [Effect.prim chosen] _] := (execPrim board controller aura [] returnAura).2.2
    | none
  let (board, _, _) := execPrim board controller aura [] chosen
  let [returned] := board.zone (.player owner .hand) | none
  return (board.cardDefOf? returned).any (·.id == card.id)

#guard temporaryItemControl == some true
#guard returnBorrowedAura == some true

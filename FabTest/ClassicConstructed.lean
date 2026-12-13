module

import FabDriver.DuelDetails
import FabCards.WTR
meta import FabDriver.DuelDetails
meta import FabCards.WTR
import FabDriver.BrowserConstructed
meta import FabDriver.BrowserConstructed

open Fab FabDriver

private def mainCards : List String :=
  ["WTR_048_R", "WTR_050_B", "WTR_051_R", "WTR_052_Y", "WTR_053_B", "WTR_054_R", "WTR_056_B",
   "WTR_057_R", "WTR_059_B", "WTR_060_R", "WTR_062_B", "WTR_063_R", "WTR_064_Y", "WTR_065_B",
   "WTR_066_R", "WTR_068_B", "WTR_167_R", "WTR_178_B", "WTR_191_R", "WTR_208_B"].flatMap
    (List.replicate 3)

private def registered (hero : String := "WTR_038") (extra : List String := []) : String :=
  String.intercalate " " ([hero, "WTR_040", "WTR_150"] ++ mainCards ++ extra)

#guard browserConstructedValidate 1 (registered) == ""
-- Armory additions must also be available in the CC catalog.
#guard browserConstructedValidate 1 (registered (extra := ["AOL_006", "APS_008_R"])) == ""
#guard browserConstructedValidate 0 (registered) != ""
#guard browserConstructedValidate 1 (registered "WTR_039") == "成人ヒーローを指定してください。"
#guard (browserConstructedValidate 1 (registered "ARC_113")).startsWith "Living Legend"
#guard (browserConstructedValidate 1 (registered (extra := ["ARC_040"]))).startsWith "Classic Constructedの禁止"
#guard (browserConstructedValidate 1 (registered (extra := ["WTR_160_Y"]))).startsWith "Classic Constructedの禁止"
#guard (browserConstructedValidate 1 (registered (extra := ["MST_066"]))).startsWith "Classic Constructedの禁止"
#guard browserConstructedValidate 1 (registered (extra := ["WTR_048_R"])) == "同じ名前・ピッチのカードは3枚までです。"
#guard browserConstructedValidate 1 (registered (extra := List.replicate 19 "WTR_224_Y")) ==
  "ヒーローとは別に、カードプールは80枚までです。"
#guard browserConstructedValidate 1 (String.intercalate " " ("WTR_038" :: mainCards.drop 1)) ==
  "デッキに入れられるカードを60枚以上登録してください。"

private def act (duel : BrowserDuel) (seat : Nat) (accept : ActionKind → Bool) :
    Option BrowserDuel := do
  let actions := legalActionsFor ⟨seat⟩ duel.game
  let index ← actions.findIdx? (accept ∘ Action.kind)
  browserConstructedMove duel (UInt32.ofNat seat) (UInt32.ofNat index)

private def fill (duel : BrowserDuel) (seat : Nat) : Option BrowserDuel :=
  let count := (legalActionsFor ⟨seat⟩ duel.game).length
  browserConstructedMove duel (UInt32.ofNat seat) (UInt32.ofNat count)

private def duelSmoke : Option Bool := do
  let deck := registered (extra := ["WTR_215_R"])
  let duel ← browserConstructedStart 1 deck deck 123
  let chosen ← act duel 0 (· == .pickFirstPlayer ⟨0⟩) <|> act duel 1 (· == .pickFirstPlayer ⟨0⟩)
  let first ← fill chosen 0
  let firstSize := (first.game.zone (.player ⟨0⟩ .deck)).length
  let first ← act first 0 (fun | .loadoutToDeck _ => true | _ => false)
  let first ← act first 0 (· == .loadoutDone)
  let second ← fill first 1
  let game ← act second 1 (· == .loadoutDone)
  guard (second.log.rows.isEmpty && (game.log.rows.filter (·.endsWith "\tdraw\t-\t1")).length == 8)
  return firstSize == 60 && game.game.config.format == .classicConstructed &&
    game.game.lifeOf ⟨0⟩ == 40 && game.game.lifeOf ⟨1⟩ == 40 &&
    (game.game.zone (.player ⟨0⟩ .deck)).length == 57 &&
    (game.game.zone (.player ⟨1⟩ .deck)).length == 56 &&
    ((browserConstructedView game 1).splitOn "\n").contains "z\topponent.hand\t4\t"

#guard duelSmoke == some true

private def selectionSmoke : Option Bool := do
  let deck := registered (extra := ["WTR_215_R"])
  let duel ← browserConstructedStart 1 deck deck 123
  let player : PlayerId := ⟨0⟩
  let first :: second :: _ := duel.game.zone (.player player .inventory) | none
  let check (frame : Frame) (automatic : Bool) :=
    let test := { duel with game := { duel.game with pending := [frame] } }
    let row := s!"u\tselection\t1\t2\t{automatic}"
    ((browserDuelView test 0).splitOn "\n").contains row &&
      !(browserDuelView test 1).contains "u\tselection"
  return check (.chooseShuffleCards player 1 [second] [first] false) false &&
    check (.chooseDiscard player 1 [second] [first]) true

#guard selectionSmoke == some true

private def logSmoke : Option Bool := do
  let p : PlayerId := ⟨0⟩
  let state : GameState := { cards := ⟨[]⟩, config := .ccDuel, phase := .actionPhase, turn := 3 }
  let hidden : Object := { timestamp := ⟨1⟩, owner := p, controller := p, kind := .createdCard ⟨"SECRET"⟩ }
  let (s, src) ← addObject state (.player p .hand) hidden .top
  let layer : Object := { hidden with kind := .layer src none 0 true }
  let (one, _) ← addObject s .stack layer .top
  let (two, _) ← addObject one .stack layer .top
  let log := DuelLog.record {} s two [.drawn p src, .damageDealt p .physical 2]
  let full := log.record two two (List.replicate 48 (.drawn p src))
  return log.encode == ["l\t1\t3\t0\tdraw\t-\t1", "l\t2\t3\t0\tdamage\t-\t2",
      "l\t3\t3\t0\ttrigger\t-\t0", "l\t4\t3\t0\ttrigger\t-\t0"] &&
    full.rows.length == 48 && full.encode.head? == some "l\t5\t3\t0\tdraw\t-\t1"

#guard logSmoke == some true

private def triggerSample (hidden : Bool) : Option (GameState × Action) := do
  let p : PlayerId := ⟨0⟩
  let q : PlayerId := ⟨1⟩
  let base : GameState := {
    config := .ccDuel, phase := .endPhase, turn := 3, active := some p, turnOrder := [p, q]
    cards := ⟨[FabCards.WTR.WTR_038]⟩ }
  let arena := (base.setLife p 20).setLife q 20
  let (s, id) ← addObject arena (if hidden then .player p .hand else .player p .hero)
    { timestamp := ⟨0⟩, owner := p, controller := p, kind := .createdCard ⟨"WTR_038"⟩ }
  let trigger : PendingTrigger := {
    id := 1, controller := p, source := id, sourceLki := captureLki s id p
    effect := .prim (.gainLife .controller (.const 2)) }
  let ready := { s with
    pendingTriggers := [trigger],
    pending := [.chooseTriggerOrder p [], .resolveStack, .priority p 0] }
  return (ready, ⟨.player p, .pickTrigger 1⟩)

-- No player sees the intermediate stack in the end phase. Both seats still need
-- the public order, without an identity for a source in hand.
private def transientLog (hidden : Bool) : Option Bool := do
  let (s, action) ← triggerSample hidden
  let index ← (legalActionsFor ⟨0⟩ s).findIdx? (· == action)
  let next ← browserDuelMove ⟨s, ⟨0⟩, {}⟩ 0 index.toUInt32
  let card := if hidden then "-" else "WTR_038"
  let expected := [s!"l\t1\t3\t0\ttrigger\t{card}\t0", "l\t2\t3\t0\tgain\t-\t2",
    s!"l\t3\t3\t0\tresolve\t{card}\t0"]
  let rows (seat : UInt32) := ((browserDuelView next seat).splitOn "\n").filter (·.startsWith "l\t")
  return (s.zone .stack).isEmpty && (next.game.zone .stack).isEmpty &&
    next.game.lifeOf ⟨0⟩ == 22 && rows 0 == expected && rows 1 == expected

#guard transientLog false == some true
#guard transientLog true == some true

-- Two stacked triggers resolve in reverse order, even when one action drains both.
private def triggerPair : Option Bool := do
  let (s, first) ← triggerSample false
  let [trigger] := s.pendingTriggers | none
  let second := { trigger with id := 2, effect := .prim (.gainLife .controller (.const 1)) }
  let start := { s with pendingTriggers := [trigger, second] }
  let ((waiting, _), log) ← (DuelLog.step {} 2048 start first).toOption
  let ((_, _), done) ← (log.step 2048 waiting ⟨.player ⟨0⟩, .pickTrigger 2⟩).toOption
  return log.count == 1 && done.rows == [
    "3\t0\ttrigger\tWTR_038\t0", "3\t0\ttrigger\tWTR_038\t0",
    "3\t0\tgain\t-\t1", "3\t0\tresolve\tWTR_038\t0",
    "3\t0\tgain\t-\t2", "3\t0\tresolve\tWTR_038\t0"]

#guard triggerPair == some true

private def equipmentSmoke : Option Bool := do
  let p : PlayerId := ⟨0⟩
  let q : PlayerId := ⟨1⟩
  let base : GameState := {
    config := .ccDuel, phase := .actionPhase, turn := 3, active := some p,
    cards := ⟨[FabCards.WTR.WTR_042, FabCards.WTR.WTR_038]⟩ }
  let helm : Object := {
    owner := q, controller := q, timestamp := ⟨0⟩, kind := .createdCard ⟨"WTR_042"⟩ }
  let (s, armor) ← addObject base (.player q .head) (helm.addCounterVal .minusOneDefense 1)
  let (s, hidden) ← addObject s (.player p .head) { helm with
    owner := p, controller := p, faceDown := true, tapped := true }
  let (s, hero) ← addObject s (.player p .hero) { helm with
    owner := p, controller := p, kind := .createdCard ⟨"WTR_038"⟩, tapped := true }
  let s := { s with activatedThisTurn := [(hero, 0), (hidden, 0)] }
  let rows := duelDetails s
  let log := DuelLog.record {} s base [.destroyed hidden, .destroyed armor]
  return rows.length == 3 && rows.contains "b\tgear\t1\t0\tWTR_042\tfalse\tfalse\t0" &&
    rows.contains "b\tgear\t0\t2\tWTR_038\ttrue\ttrue\t-" &&
    (duelDetails { s with phase := .setup }).isEmpty &&
    log.encode == ["l\t1\t3\t1\tgearDestroyed\tWTR_042\t0"] &&
    (DuelLog.record {} s base []).encode.isEmpty

#guard equipmentSmoke == some true

private def detailFixture (damage : Nat) : Option GameState := do
  let p : PlayerId := ⟨0⟩
  let q : PlayerId := ⟨1⟩
  let s : GameState := {
    config := .ccDuel, phase := .actionPhase, turn := 3, active := some p,
    cards := ⟨[FabCards.WTR.WTR_057_R, FabCards.WTR.WTR_051_R, FabCards.WTR.WTR_038]⟩ }
  let card (who : PlayerId) (name : String) : Object :=
    { owner := who, controller := who, timestamp := ⟨0⟩, kind := .createdCard ⟨name⟩ }
  let (s, hero) ← addObject s (.player p .hero) (card p "WTR_038")
  let (s, atk) ← addObject s .combatChain (card p "WTR_057_R")
  let (s, block) ← addObject s .combatChain ((card q "WTR_051_R").addCounterVal .minusOneDefense damage)
  let (s, secret) ← addObject s (.player q .arsenal)
    { card q "SECRET" with faceDown := true, extraCounters := [("SECRET", 1)] }
  let link : ChainLink := {
    linkId := ⟨1⟩, attacker := p, defender := q, attack := some atk,
    defending := [block], attackLki := captureLki s atk p }
  let buff : ContinuousEffect := {
    id := 1, controller := p, source := hero, target := .obj atk,
    op := .addPower 2, timestamp := ⟨1⟩, duration := .thisChainLink }
  return { s with
    combat := some { step := .reaction, links := [link] },
    activeEffects := [buff, { buff with
      id := 2, controller := q, source := secret,
      target := .obj secret, op := .addDefense 1, duration := .thisTurn }] }

#guard (detailFixture 1).map duelDetails == some [
  "b\tattack\tWTR_057_R\t8\t10\t10", "b\tcontext\tWTR_057_R\teffect\tpower:2\tWTR_038",
  "b\ttotal\t0\t6", "b\tdefend\tWTR_051_R\t7\t6\t6",
  "b\tcontext\tWTR_051_R\tcounter\tminus-one-defense\t1",
  "b\teffect\t0\tWTR_038\tcard:WTR_057_R\tpower:2\tlink\tfalse\t1",
  "b\teffect\t1\t-\tcard:-\tdefense:1\tturn\tfalse\t1",
  "b\tcounter\t1\t2\tWTR_051_R\tminus-one-defense\t1"]

#guard (detailFixture 9).any fun s =>
  (duelDetails s).take 6 == [
    "b\tattack\tWTR_057_R\t8\t10\t10", "b\tcontext\tWTR_057_R\teffect\tpower:2\tWTR_038",
    "b\ttotal\t0\t0", "b\tdefend\tWTR_051_R\t7\t-2\t0",
    "b\tcontext\tWTR_051_R\tcounter\tminus-one-defense\t9", "b\tcontext\tWTR_051_R\tfloor\t-2"]

-- Group and tracked targets attach only to public cards, never to their hidden siblings.
#guard (detailFixture 1).any fun s =>
  match s.activeEffects with
  | [buff, hidden] =>
    let group := { buff with target := .objects [⟨1⟩, hidden.source] }
    let tracked := { hidden with target := .playTrackedCard ⟨2⟩ }
    let rows := duelDetails { s with activeEffects := [group, tracked] }
    rows.contains "b\tcontext\tWTR_057_R\teffect\tpower:2\tWTR_038" &&
      rows.contains "b\tcontext\tWTR_051_R\teffect\tdefense:1\t-" &&
      rows.contains "b\teffect\t0\tWTR_038\tgroup\tpower:2\tlink\tfalse\t1" &&
      !rows.any (·.contains "SECRET")
  | _ => false

-- A future buff must not appear on the current attack.
#guard (detailFixture 1).any fun s =>
  match s.activeEffects with
  | [buff, hidden] =>
    let future := { buff with waitsForNextTurn := true }
    let restriction := { hidden with op := .cantDrawCards, target := .player hidden.controller }
    let rows := duelDetails { s with activeEffects := [future, restriction] }
    !rows.contains "b\tcontext\tWTR_057_R\teffect\tpower:2\tWTR_038" &&
      rows.contains "b\teffect\t1\t-\tplayer:1\tnoDraw\tturn\tfalse\t1"
  | _ => false

-- Same face in both hands. Only the acting seat receives a decision for its own object.
private def decisionFixture (points : Nat) : Option (List String × List String) := do
  let p : PlayerId := ⟨0⟩
  let q : PlayerId := ⟨1⟩
  let base : GameState := {
    config := .ccDuel, phase := .actionPhase, active := some p, turnOrder := [p, q],
    pending := [.priority p 0], cards := ⟨[FabCards.WTR.WTR_057_R]⟩ }
  let card (who : PlayerId) : Object :=
    { owner := who, controller := who, timestamp := ⟨0⟩, kind := .createdCard ⟨"WTR_057_R"⟩ }
  let (s, _) ← addObject base (.player p .hand) (card p)
  let (s, _) ← addObject s (.player q .hand) (card q)
  let s := s.setPool p { actionPoints := points }
  return (handDecisions s p (legalActionsFor p s), handDecisions s q (legalActionsFor q s))

#guard decisionFixture 0 == some (["h\t0\tplay\tpoints"], [])
#guard decisionFixture 1 == some (["h\t0\tplay\tallowed"], [])

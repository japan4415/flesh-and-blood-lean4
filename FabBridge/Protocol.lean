import Fab
import FabBridge.Session
import FabDriver.DecisionProgress
import FabDriver.DuelDetails
import Lean.Data.Json

/-!
# FabBridge.Protocol

Compact JSON serialization for `GameSession` observations (`PlayerView` + sanitized events +
structured legal actions) and deserialization for `DeckLoadout` / `SessionConfig`.
-/

namespace FabBridge

open Fab
open Lean (Json)

private def phaseStr : Phase → String
  | .setup => "setup"
  | .startPhase => "start_phase"
  | .actionPhase => "action_phase"
  | .endPhase => "end_phase"

private def meldModeStr : MeldMode → String
  | .left => "left"
  | .right => "right"
  | .both => "both"

private def relPlayerStr (me : PlayerId) (target : PlayerId) : String :=
  if target == me then "me" else "opp"

private def optNatJson : Option Nat → Json
  | none => Json.null
  | some n => Json.num n

private def optStrJson : Option String → Json
  | none => Json.null
  | some s => Json.str s

/-- Structured action encoding carrying `kind`, up to 3 referenced `ObjId`s, `as_instant`,
`meld_mode`, relative player target, and numeric/bool parameters. -/
def encodeAction (s : GameState) (me : PlayerId) (idx : Nat) (a : Action) : Json :=
  let (kind, o1, o2, o3, asInst, meld, relP, numP, flagP) :
      String × Option Nat × Option Nat × Option Nat × Bool × Option String × Option String × Option Nat × Option Bool :=
    match a.kind with
    | .pass => ("pass", none, none, none, false, none, none, none, none)
    | .playCard id asInstant mode =>
      ("play_card", some id.n, none, none, asInstant, some (meldModeStr mode), none, none, none)
    | .attackWeapon wid => ("attack_weapon", some wid.n, none, none, false, none, none, none, none)
    | .activateAbility src abilityIdx t1 t2 =>
      ("activate_ability", some src.n, t1.map (·.n), t2.map (·.n), false, none, none, some abilityIdx, none)
    | .defendCard id => ("defend_card", some id.n, none, none, false, none, none, none, none)
    | .defendDone => ("defend_done", none, none, none, false, none, none, none, none)
    | .pitchCard id => ("pitch_card", some id.n, none, none, false, none, none, none, none)
    | .cancelPlay => ("cancel_play", none, none, none, false, none, none, none, none)
    | .pickMode mIdx => ("pick_mode", none, none, none, false, none, none, some mIdx, none)
    | .pickHeroTarget h => ("pick_hero_target", none, none, none, false, none, some (relPlayerStr me h), none, none)
    | .pickWeaponTarget id => ("pick_weapon_target", some id.n, none, none, false, none, none, none, none)
    | .pickObjectTarget id => ("pick_object_target", some id.n, none, none, false, none, none, none, none)
    | .pickMay choice => ("pick_may", none, none, none, false, none, none, none, some choice)
    | .pickVariableResources amt => ("pick_variable_resources", none, none, none, false, none, none, amt, none)
    | .handToDeckPick id => ("hand_to_deck_pick", some id.n, none, none, false, none, none, none, none)
    | .pickDiscardCard id => ("pick_discard_card", some id.n, none, none, false, none, none, none, none)
    | .pickShuffleCard choice => ("pick_shuffle_card", choice.map (·.n), none, none, false, none, none, none, none)
    | .pickHandCostCard id => ("pick_hand_cost_card", some id.n, none, none, false, none, none, none, none)
    | .pickGraveyardCost choice => ("pick_graveyard_cost", choice.map (·.n), none, none, false, none, none, none, none)
    | .optPick putOnTop mcard =>
      let resolved := match mcard with
        | some id => some id.n
        | none =>
          match s.pending with
          | .chooseOpt _ first _ _ _ :: _ => some first.n
          | _ => none
      ("opt_pick", resolved, none, none, false, none, none, none, some putOnTop)
    | .arsenalPut id => ("arsenal_put", some id.n, none, none, false, none, none, none, none)
    | .arsenalSkip => ("arsenal_skip", none, none, none, false, none, none, none, none)
    | .pitchReturnPick id => ("pitch_return_pick", some id.n, none, none, false, none, none, none, none)
    | .pickFirstPlayer first => ("pick_first_player", none, none, none, false, none, some (relPlayerStr me first), none, none)
    | .loadoutEquip id => ("loadout_equip", some id.n, none, none, false, none, none, none, none)
    | .loadoutToDeck id => ("loadout_to_deck", some id.n, none, none, false, none, none, none, none)
    | .loadoutDone => ("loadout_done", none, none, none, false, none, none, none, none)
    | .pickTriggerStart start => ("pick_trigger_start", none, none, none, false, none, some (relPlayerStr me start), none, none)
    | .pickTrigger tid hero t1 t2 =>
      let trigSrc := (s.pendingTriggers.find? fun t => t.id == tid).map (·.source.n)
      ("pick_trigger", trigSrc, t1.map (·.n), t2.map (·.n), false, none, hero.map (relPlayerStr me), some tid, none)
    | .pickTriggerGraveyardCard id => ("pick_trigger_graveyard", some id.n, none, none, false, none, none, none, none)
    | .pickReplacement choice => ("pick_replacement", none, none, none, false, none, none, choice, none)
    | .concede => ("concede", none, none, none, false, none, none, none, none)
    | .offerDraw => ("offer_draw", none, none, none, false, none, none, none, none)
    | .acceptDraw => ("accept_draw", none, none, none, false, none, none, none, none)
    | .declineDraw => ("decline_draw", none, none, none, false, none, none, none, none)
    | _ => ("other", none, none, none, false, none, none, none, none)
  Json.mkObj [
    ("idx", Json.num idx),
    ("kind", Json.str kind),
    ("obj1", optNatJson o1),
    ("obj2", optNatJson o2),
    ("obj3", optNatJson o3),
    ("as_instant", Json.bool asInst),
    ("meld_mode", optStrJson meld),
    ("rel_player", optStrJson relP),
    ("num_param", optNatJson numP),
    ("flag_param", match flagP with | none => Json.null | some b => Json.bool b)
  ]

private def encodeVisibleObj (s : GameState) (oid : ObjId) : VisibleObj → Json
  | .faceDown =>
    Json.mkObj [
      ("oid", Json.num oid.n),
      ("face_down", Json.bool true)
    ]
  | .faceUp o =>
    let cid := match o.kind with
      | .card _ c | .createdCard c | .token c => some c.val
      | .layer src _ _ _ | .attackProxy src _ => (s.cardDefOf? src).map (·.id.val)
    Json.mkObj [
      ("oid", Json.num oid.n),
      ("card_id", optStrJson cid),
      ("owner", Json.num o.owner.n),
      ("tapped", Json.bool o.tapped),
      ("face_down", Json.bool o.faceDown),
      ("plus_p", Json.num o.plusPowerCounters),
      ("minus_d", Json.num o.minusDefenseCounters)
    ]

private def encodeZone (s : GameState) (p : PlayerId) (name : String) (z : Zone) : String × Json :=
  let vis := viewZone p s z
  let val := match vis with
    | .countOnly n => Json.mkObj [("count", Json.num n)]
    | .entries es =>
      let ids := s.zone z
      let items := (ids.zip es).filterMap fun (oid, mv) =>
        mv.map (encodeVisibleObj s oid)
      Json.mkObj [
        ("count", Json.num es.length),
        ("items", Json.arr items.toArray)
      ]
  (name, val)

private def encodeEvent (ev : BridgeEvent) : Json :=
  Json.mkObj [
    ("kind", Json.str ev.kind),
    ("owner", optNatJson ev.owner),
    ("card_id", optStrJson ev.cardId),
    ("count", optNatJson ev.count),
    ("detail", optStrJson ev.detail)
  ]

private def zoneCardIds (s : GameState) (z : Zone) (limit : Nat := 64) : Json :=
  let ids := (s.zone z).take limit
  let cids := ids.filterMap fun oid => (s.cardDefOf? oid).map fun cd => Json.str cd.id.val
  Json.arr cids.toArray

/-- Summarize public `s.activeEffects` (formally proven I10-public in `Fab/Invariant/Info.lean`)
into compact tactical flags for `actor` vs `opp`. -/
private def encodeActiveEffectsSummary (s : GameState) (actor opp : PlayerId) : Json :=
  let (sDom, sPwr, oDom, oPwr, sCantGain, oCantGain) :=
    s.activeEffects.foldl (init := (false, (0 : Int), false, (0 : Int), false, false))
      fun (sDom, sPwr, oDom, oPwr, sCG, oCG) ef =>
        let appliesNextAttackFor (p : PlayerId) : Bool :=
          let ars := s.zone (.player p .arsenal)
          match ef.target with
          | .nextAttackCard _ _ | .nextAttack _ | .nextAttackWithCost _ | .nextWeaponAttack _ | .nextPermanentAttack _ =>
            ef.controller == p
          | .nextAttackBy q => q == p
          | .allAttacks _ | .allFaceUpArsenalAttacks _ | .playerAttacks _ =>
            ef.controller == p
          | .obj oid | .playTrackedCard oid =>
            ars.contains oid
          | .objects oids =>
            oids.any (ars.contains ·)
          | _ => false
        let isNextForSelf := appliesNextAttackFor actor
        let isNextForOpp := appliesNextAttackFor opp
        match ef.op with
        | .grantKeyword .dominate =>
          (sDom || isNextForSelf, sPwr, oDom || isNextForOpp, oPwr, sCG, oCG)
        | .addPower d =>
          (sDom, sPwr + (if isNextForSelf then d else 0),
           oDom, oPwr + (if isNextForOpp then d else 0), sCG, oCG)
        | .subPower d =>
          let di : Int := Int.ofNat d
          (sDom, sPwr - (if isNextForSelf then di else 0),
           oDom, oPwr - (if isNextForOpp then di else 0), sCG, oCG)
        | .cantGainAttackActionPower =>
          let forSelf := match ef.target with
            | .player p | .nextAttackBy p => p == actor
            | _ => ef.controller == actor
          let forOpp := match ef.target with
            | .player p | .nextAttackBy p => p == opp
            | _ => ef.controller == opp
          (sDom, sPwr, oDom, oPwr, sCG || forSelf, oCG || forOpp)
        | _ => (sDom, sPwr, oDom, oPwr, sCG, oCG)
  Json.mkObj [
    ("self_next_atk_dominate", Json.bool sDom),
    ("self_next_atk_power_mod", Json.num sPwr),
    ("opp_next_atk_dominate", Json.bool oDom),
    ("opp_next_atk_power_mod", Json.num oPwr),
    ("self_cant_gain_power", Json.bool sCantGain),
    ("opp_cant_gain_power", Json.bool oCantGain)
  ]

/-- Resolve a public or self-owned `ObjId` (including stack layers / attack proxies) to `(oid, card_id, owner)`.
Strictly respects I10: never reveals opponent's hidden hand, deck, or face-down cards. -/
private def resolveVisibleSource? (s : GameState) (actor : PlayerId) (oid : ObjId) :
    Option (ObjId × String × Nat) :=
  let opp : PlayerId := ⟨1 - actor.n⟩
  let isOppHidden (id : ObjId) : Bool :=
    (s.zone (.player opp .hand)).contains id ||
    (s.zone (.player opp .deck)).contains id ||
    ((s.zone (.player opp .arsenal)).contains id && (s.obj? id).map (·.faceDown) == some true)
  match s.obj? oid with
  | none => none
  | some obj =>
    match obj.kind with
    | .layer srcObj lki _ _ | .attackProxy srcObj lki =>
      if isOppHidden srcObj then none
      else
        match s.obj? srcObj with
        | some sobj =>
          match sobj.kind.cardId? with
          | some cid => some (srcObj, cid.val, sobj.owner.n)
          | none => lki.bind fun snap => snap.cardId.map fun cid => (srcObj, cid.val, obj.owner.n)
        | none => lki.bind fun snap => snap.cardId.map fun cid => (srcObj, cid.val, obj.owner.n)
    | other =>
      if isOppHidden oid then none
      else other.cardId?.map fun cid => (oid, cid.val, obj.owner.n)

private def frameKindStr : Frame → String
  | .priority .. => "priority"
  | .defendPick .. => "defend_pick"
  | .choosePitch .. => "choose_pitch"
  | .chooseOptionalPlayCost .. => "choose_optional_cost"
  | .chooseMode .. | .chooseModal .. => "choose_mode"
  | .choosePlayHero .. | .choosePlayWeapon .. | .choosePlayObject .. => "choose_target"
  | .chooseMay .. => "choose_may"
  | .chooseShuffleCards .. => "choose_shuffle_cards"
  | .chooseDiscard .. => "choose_discard"
  | .chooseHandToDeck .. => "choose_hand_to_deck"
  | .chooseHandCardCost .. | .chooseGraveyardCost .. | .choosePermanentCost .. | .chooseVariableResources .. => "choose_cost"
  | .chooseOpt .. => "choose_opt"
  | .chooseArsenal .. => "choose_arsenal"
  | .choosePitchOrder .. => "choose_pitch_order"
  | .chooseTriggerStart .. => "choose_trigger_start"
  | .chooseTriggerOrder .. => "choose_trigger_order"
  | .chooseTriggerMode .. | .chooseTriggerGraveyard .. => "choose_trigger_param"
  | .chooseReplacement .. | .choosePitchResourceReplacement .. => "choose_replacement"
  | .chooseEffectPayment .. | .choosePreventionPitch .. => "choose_payment"
  | _ => "other"

private def frameSourceOid? : Frame → Option ObjId
  | .chooseMode _ lid .. | .chooseAttackRecipient _ lid .. | .choosePlayHero _ lid ..
  | .choosePlayWeapon _ lid .. | .choosePlayObject _ lid .. | .choosePitch _ lid ..
  | .chooseOptionalPlayCost _ lid .. | .chooseVariableResources _ lid ..
  | .chooseGraveyardCost _ lid .. | .chooseHandCardCost _ lid ..
  | .choosePermanentCost _ lid .. | .chooseAfflictionController _ lid ..
  | .finishResolve lid => some lid
  | .run _ src .. | .chooseMay _ src .. | .chooseModal _ src ..
  | .chooseDamageOrder _ _ src .. => some src
  | .chooseTriggerMode _ _ trig | .chooseTriggerGraveyard _ _ trig .. => some trig.source
  | .choosePitchResourceReplacement _ card .. => some card
  | .combatStep _ atkId => some atkId
  | _ => none

/-- Encode the I10-safe source card & pending trigger context causing the current player decision. -/
private def encodePromptContext (s : GameState) (actor : PlayerId) : Json :=
  let headKind := match s.pending.head? with
    | some f => frameKindStr f
    | none => "none"
  let directSrc? : Option ObjId :=
    match s.pending.findSome? frameSourceOid? with
    | some oid => some oid
    | none =>
      match s.pending.head? with
      | some (.defendPick _) => s.combat.bind (·.activeLink?) |>.bind (·.attack)
      | _ => none
  let srcJson := match directSrc?.bind (resolveVisibleSource? s actor) with
    | none => Json.null
    | some (oid, cid, owner) =>
      Json.mkObj [
        ("oid", Json.num oid.n),
        ("card_id", Json.str cid),
        ("owner", Json.num owner)
      ]
  let trigItems := s.pendingTriggers.filterMap fun trig =>
    (resolveVisibleSource? s actor trig.source).map fun (oid, cid, _) =>
      Json.mkObj [
        ("oid", Json.num oid.n),
        ("card_id", Json.str cid),
        ("controller", Json.num trig.controller.n)
      ]
  Json.mkObj [
    ("frame_kind", Json.str headKind),
    ("source", srcJson),
    ("pending_triggers", Json.arr trigItems.toArray)
  ]

/-- Encode the full step response for a `GameSession`.
When `includeOracle` is true (training-only Asymmetric Critic), appends hidden
opponent hand/arsenal and top-4 deck card IDs under `"oracle"`. -/
def encodeSessionResponse
    (slot : Nat) (sess : GameSession) (includeView : Bool := true) (includeOracle : Bool := false) : Json :=
  let s := sess.game
  let done := s.result.isSome || sess.truncated
  let winnerJson : Json := match s.result with
    | some (.won [w]) => Json.num w.n
    | _ => Json.null
  let resultStr : String := match s.result with
    | some (.won _) => "won"
    | some (.draw _) => "draw"
    | none => if sess.truncated then "truncated" else "ongoing"
  let actor := sess.activeActor.getD ⟨0⟩
  let opp : PlayerId := ⟨1 - actor.n⟩
  let viewJson : Json :=
    if !includeView then Json.null
    else
      let pv := view actor s
      let selfPool := s.poolOf actor
      let oppPool := s.poolOf opp
      let combatJson := match s.combat with
        | none => Json.null
        | some cc =>
          let (totalDef, hasDom, hasOver, hasGA, hasCrush, defFromHand, atkIsWeapon) :=
            match cc.activeLink? with
            | some link =>
              let atkWeapon := match link.attack.bind s.cardDefOf? with
                | some cd => cd.front.types.contains .weapon
                | none => false
              (linkTotalDefense s link,
               linkHasKeyword s link .dominate,
               linkHasKeyword s link .overpower,
               linkHasKeyword s link .goAgain,
               linkHasKeyword s link .crush,
               link.defendingFromHand.length,
               atkWeapon)
            | none => (0, false, false, false, false, 0, false)
          Json.mkObj [
            ("step", Json.str (FabDriver.combatStepStr cc.step)),
            ("damage", optNatJson (FabDriver.combatDamage? s cc)),
            ("links", Json.num cc.links.length),
            ("attack_power", optNatJson pv.attackPower),
            ("total_defense", Json.num totalDef),
            ("dominate", Json.bool hasDom),
            ("overpower", Json.bool hasOver),
            ("go_again", Json.bool hasGA),
            ("crush", Json.bool hasCrush),
            ("defending_from_hand", Json.num defFromHand),
            ("attack_is_weapon", Json.bool atkIsWeapon)
          ]
      let namedZones : List (String × Zone) := [
        ("self_hero", .player actor .hero),
        ("self_head", .player actor .head),
        ("self_chest", .player actor .chest),
        ("self_arms", .player actor .arms),
        ("self_legs", .player actor .legs),
        ("self_weapon", .player actor .weapon),
        ("self_permanent", .player actor .permanent),
        ("self_hand", .player actor .hand),
        ("self_arsenal", .player actor .arsenal),
        ("self_pitch", .player actor .pitch),
        ("self_graveyard", .player actor .graveyard),
        ("self_banished", .player actor .banished),
        ("self_deck", .player actor .deck),
        ("opp_hero", .player opp .hero),
        ("opp_head", .player opp .head),
        ("opp_chest", .player opp .chest),
        ("opp_arms", .player opp .arms),
        ("opp_legs", .player opp .legs),
        ("opp_weapon", .player opp .weapon),
        ("opp_permanent", .player opp .permanent),
        ("opp_hand", .player opp .hand),
        ("opp_arsenal", .player opp .arsenal),
        ("opp_pitch", .player opp .pitch),
        ("opp_graveyard", .player opp .graveyard),
        ("opp_banished", .player opp .banished),
        ("opp_deck", .player opp .deck),
        ("combat_chain", .combatChain),
        ("stack", .stack)
      ]
      let zonesObj := Json.mkObj (namedZones.map fun (nm, z) => encodeZone s actor nm z)
      let progress := match FabDriver.decisionProgress s actor sess.cachedActions with
        | none => Json.null
        | some (.selection count limit automatic targets) =>
          let extra := if targets.isEmpty then [] else
            -- Older clients reserve mode zero for confirmation. Keep automatic choices separate.
            [(if automatic then "requiredDestroyTargets" else "destroyTargets", Json.arr (targets.map fun id => Json.num id.n).toArray)]
          Json.mkObj ([("kind", Json.str "selection"), ("count", Json.num count),
            ("limit", Json.num limit), ("automatic", Json.bool automatic)] ++ extra)
        | some (.payment resources chi yields) =>
          let gains := yields.map fun (id, r, c) =>
            (toString id.n, Json.mkObj [("resources", Json.num r), ("chi", Json.num c)])
          Json.mkObj [("kind", Json.str "payment"), ("resources", Json.num resources),
            ("chi", Json.num chi), ("gains", Json.mkObj gains)]
      let selJson := Json.arr (pv.selectionChoices.map fun (oid, cid) =>
        Json.mkObj [("oid", Json.num oid.n), ("card_id", Json.str cid.val)]).toArray
      let deckTopJson := match pv.deckTop with
        | none => Json.null
        | some (oid, cid) => Json.mkObj [("oid", Json.num oid.n), ("card_id", Json.str cid.val)]
      Json.mkObj [
        ("self_life", Json.num (s.lifeOf actor)),
        ("opp_life", Json.num (s.lifeOf opp)),
        ("self_ap", Json.num selfPool.actionPoints),
        ("self_res", Json.num selfPool.resources),
        ("self_chi", Json.num selfPool.chi),
        ("opp_ap", Json.num oppPool.actionPoints),
        ("opp_res", Json.num oppPool.resources),
        ("combat", combatJson),
        ("active_effects", encodeActiveEffectsSummary s actor opp),
        ("prompt_context", encodePromptContext s actor),
        ("decision_progress", progress),
        ("deck_top", deckTopJson),
        ("selection_choices", selJson),
        ("zones", zonesObj)
      ]
  let oracleJson : Json :=
    if !includeOracle then Json.null
    else
      Json.mkObj [
        ("opp_hand", zoneCardIds s (.player opp .hand) 16),
        ("opp_arsenal", zoneCardIds s (.player opp .arsenal) 4),
        ("self_deck_top4", zoneCardIds s (.player actor .deck) 4),
        ("opp_deck_top4", zoneCardIds s (.player opp .deck) 4)
      ]
  let actionsJson := Json.arr
    (sess.cachedActions.zipIdx.map fun (a, i) => encodeAction s actor i a).toArray
  let eventsJson := Json.arr (sess.pendingEvents.map encodeEvent).toArray
  let history := if includeView && sess.template.config.duelLog then
      [("duel_log", Json.arr (sess.log.encode.map Json.str).toArray),
       ("duel_details", Json.arr ((FabDriver.duelDetails s ++
         FabDriver.handDecisions s actor sess.cachedActions).map Json.str).toArray)]
    else []
  Json.mkObj (history ++ [
    ("ok", Json.bool true),
    ("slot", Json.num slot),
    ("done", Json.bool done),
    ("truncated", Json.bool sess.truncated),
    ("rolled_back", Json.bool sess.lastRolledBack),
    ("result", Json.str resultStr),
    ("winner", winnerJson),
    ("turn", Json.num s.turn),
    ("phase", Json.str (phaseStr s.phase)),
    ("decisions", Json.num sess.decisions),
    ("active_player", optNatJson (s.active.map (·.n))),
    ("active_actor", optNatJson (sess.activeActor.map (·.n))),
    ("num_actions", Json.num sess.cachedActions.length),
    ("legal_actions", actionsJson),
    ("view", viewJson),
    ("oracle", oracleJson),
    ("events", eventsJson)
  ])

/-- Parse a `DeckLoadout` from JSON object `{"hero": ..., "pool": [...], "equip": [...], "deck": [...]}`. -/
def parseDeckLoadout (j : Json) : Except String DeckLoadout := do
  let hero ← j.getObjValAs? String "hero"
  let pool ← j.getObjValAs? (Array String) "pool"
  let equip := (j.getObjValAs? (Array String) "equip").toOption.getD #[]
  let deck := (j.getObjValAs? (Array String) "deck").toOption.getD #[]
  return {
    hero := ⟨hero⟩
    pool := pool.toList.map CardId.mk
    equip := equip.toList.map CardId.mk
    deck := deck.toList.map CardId.mk
  }

/-- Parse optional `SessionConfig` fields from a JSON object. -/
def parseSessionConfig (j : Json) : SessionConfig :=
  { format := (j.getObjValAs? String "format").toOption.getD "silver_age"
    autoLoadout := (j.getObjValAs? Bool "auto_loadout").toOption.getD true
    firstPlayerPolicy := (j.getObjValAs? String "first_player_policy").toOption.getD "chooser_first"
    duelLog := (j.getObjValAs? Bool "duel_log").toOption.getD false
    autoSingleChoice := (j.getObjValAs? Bool "auto_single_choice").toOption.getD true
    allowConcede := (j.getObjValAs? Bool "allow_concede").toOption.getD false
    suppressCancelPlay := (j.getObjValAs? Bool "suppress_cancel_play").toOption.getD true
    stepFuel := (j.getObjValAs? Nat "step_fuel").toOption.getD 2048
    maxTurns := (j.getObjValAs? Nat "max_turns").toOption.getD 100
    maxDecisions := (j.getObjValAs? Nat "max_decisions").toOption.getD 2000 }

end FabBridge

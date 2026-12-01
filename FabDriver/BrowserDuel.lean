module

public import FabDriver.Run
public import Fab.Tournament.Match

public section

namespace FabDriver

open Fab

/-- Host-side state for one browser duel. Randomness advances only on accepted transitions. -/
structure BrowserDuel where
  /-- Authoritative Lean engine state. -/
  game : GameState
  /-- Randomness for chance frames. -/
  rng : Rng

private def draftChoice (draft : BoosterDraft.State) (seat : PlayerId)
    (hero : CardId) : Option BoosterDraft.DeckChoice := do
  let picks ← (draft.view seat).bind (·.drafted)
  let heroDef ← draft.db.find? hero
  let allowed id := decide (CardAllowedForHero draft.db heroDef id)
  let count := picks.countP fun id => allowed id && (draft.db.find? id).any CardDef.isDeckCard
  let weapons := draft.product.basics.filter fun id => allowed id && (draft.db.find? id).any CardDef.isWeapon
  let basics := weapons ++ List.replicate (30 - count) ⟨"WTR_224_Y"⟩
  let choice : BoosterDraft.DeckChoice := ⟨hero, basics⟩
  let _ ← (draft.deck seat choice).toOption
  return choice

/-- Young heroes available to this seat for a duel from its completed WTR draft. -/
def browserDraftHeroes (draft : BoosterDraft.State) (seat : UInt32) : String :=
  let options := draft.product.basics.filter fun id =>
    (draft.db.find? id).any CardDef.isYoungHero && (draftChoice draft ⟨seat.toNat⟩ id).isSome
  String.intercalate " " (options.map (·.val))

private def chanceInput (duel : BrowserDuel) : Option (ActionKind × Rng) :=
  match duel.game.pending with
  | .chanceFirstPlayer :: _ =>
    let (i, rng) := duel.rng.nextNat duel.game.playerCount
    some (.chanceFirstChooser ⟨i⟩, rng)
  | .chanceShuffle zone :: _ =>
    let (order, rng) := duel.rng.shuffle (duel.game.zone zone)
    some (.shuffleOrder order, rng)
  | .chanceDie6 .. :: _ =>
    let (roll, rng) := duel.rng.nextNat 6
    some (.die6Roll (roll + 1), rng)
  | _ => none

private def chance : Nat → BrowserDuel → Option BrowserDuel
  | 0, _ => none
  | n + 1, duel =>
    match chanceInput duel with
    | none => some duel
    | some (kind, rng) => do
      let result ← (step 2048 duel.game ⟨.chance, kind⟩).toOption
      chance n ⟨result.1, rng⟩

/-- Start a browser game from registered card-pools and an explicit format. -/
def startConstructedBrowserDuel (cfg : GameConfig) (db : CardDB) (first second : DeckList)
    (seed : UInt32) : Option BrowserDuel := do
  let game ← GameState.initial cfg db [first, second]
  chance 16 ⟨game, ⟨seed.toUInt64⟩⟩

/-- Start a Swiss best-of-one game from two seats' drafted cards and basic supplies. -/
def startBrowserDuel (draft : BoosterDraft.State) (firstSeat secondSeat : Nat) (first second : String)
    (seed : UInt32) : Option BrowserDuel := do
  let a : PlayerId := ⟨firstSeat⟩
  let b : PlayerId := ⟨secondSeat⟩
  let first ← draftChoice draft a ⟨first⟩
  let second ← draftChoice draft b ⟨second⟩
  let game ← GameState.initialDraft draft (a, first) (b, second) MatchState.swissBo1.gameConfig.ruleSet
  chance 16 ⟨game, ⟨seed.toUInt64⟩⟩

private def modePreview (s : GameState) (index : Nat) : String × Option ObjId × String :=
  match s.pending.head? with
  | some (.chooseModal _ _ _ _ modes _) =>
    match modes[index]? with
    | some (.prim (.moveCard (.declared id) .hand .top false)) => ("returnToHand", some id, "")
    | some (.prim (.stealPermanentForActionPhase _ _ (some id))) => ("takeItem", some id, "")
    | _ => ("mode", none, toString (index + 1))
  | _ => ("mode", none, toString (index + 1))

private def actionPreview (s : GameState) : ActionKind → String × Option ObjId × String
  | .pickFirstPlayer p => ("first", none, toString p.n)
  | .loadoutEquip id => ("equip", some id, "")
  | .loadoutToDeck id => ("deck", some id, "")
  | .loadoutDone => ("ready", none, "")
  | .pass => ("pass", none, "")
  | .playCard id instant mode =>
    let title := match mode with
      | .left =>
        if (s.cardDefOf? id).any (·.splitRight.isSome) then "play-left"
        else if instant then "instant" else "play"
      | .right => "play-right"
      | .both => "meld"
    (title, some id, "")
  | .attackWeapon id => ("attack", some id, "")
  | .activateAbility obj idx target second =>
    ("ability", some obj, String.intercalate " " ([toString (idx + 1)] ++
      ([target, second].filterMap id |>.map fun o => toString o.n)))
  | .defendCard id => ("defend", some id, "")
  | .defendDone => ("defendDone", none, "")
  | .pitchCard id => ("pitch", some id, "")
  | .cancelPlay => ("cancel", none, "")
  | .pickMode idx => modePreview s idx
  | .pickHeroTarget p => ("heroTarget", none, toString p.n)
  | .pickWeaponTarget id => ("weaponTarget", some id, "")
  | .pickObjectTarget id => ("objectTarget", some id, "")
  | .pickMay yes => (if yes then "yes" else "no", none, "")
  | .pickVariableResources x => ("resources", none, (x.map toString).getD "-")
  | .handToDeckPick id => ("handToDeck", some id, "")
  | .pickDiscardCard id => ("discard", some id, "")
  | .pickShuffleCard id => (if id.isSome then "select" else "confirm", id, "")
  | .pickHandCostCard id => ("handCost", some id, "")
  | .pickGraveyardCost id => (if id.isSome then "graveCost" else "no", id, "")
  | .optPick top id => (if top then "top" else "bottom", id, "")
  | .arsenalPut id => ("arsenal", some id, "")
  | .arsenalSkip => ("skipArsenal", none, "")
  | .pitchReturnPick id => ("pitchReturn", some id, "")
  | .concede => ("concede", none, "")
  | .offerDraw => ("offerDraw", none, "")
  | .acceptDraw => ("acceptDraw", none, "")
  | .declineDraw => ("declineDraw", none, "")
  | .pickTriggerStart p => ("triggerStart", none, toString p.n)
  | .pickTrigger trigger hero equipment =>
    ("trigger", equipment, toString trigger ++ " " ++ ((hero.map (toString ∘ (·.n))).getD "-"))
  | .pickTriggerGraveyardCard id => ("graveTarget", some id, "")
  | .pickReplacement choice => ("replacement", none, (choice.map toString).getD "-")
  | _ => ("choose", none, "")
private def visibleObjects (s : GameState) (zone : Zone) : VisibleZone → List (Option (ObjId × Object))
  | .countOnly _ => []
  | .entries entries => entries.zip (s.zone zone) |>.map fun (visible, obj) =>
    match visible with
    | some (.faceUp o) => some (obj, o)
    | _ => none

private def shownCard (known : List (ObjId × CardId)) (obj : Object) : Option CardId :=
  match obj.kind with
  | .layer source .. | .attackProxy source _ => known.lookup source
  | kind => kind.cardId?

private def combatStepName : CombatStep → String
  | .layer => "layer"
  | .attack => "attack"
  | .defend => "defend"
  | .reaction => "reaction"
  | .damage => "damage"
  | .resolution => "resolution"
  | .close => "close"

private def subjectFields (s : GameState) (known : List (ObjId × CardId))
    (subject : Option ObjId) : List String :=
  let visible := subject.bind fun id =>
    (known.lookup id <|> (s.obj? id).bind (fun obj =>
      match obj.kind with
      | .layer .. | .attackProxy .. => shownCard known obj
      | _ => none)).map fun card => (id, card)
  [visible.map (toString ∘ (·.1.n)) |>.getD "-", visible.map (·.2.val) |>.getD "-"]

private def decisionPreview (s : GameState) (observer : PlayerId) :
    String × Option ObjId × Option Nat :=
  let stack := (s.zone .stack).head?
  let attack := (s.combat.bind CombatChain.activeLink?).bind fun link =>
    link.attack <|> link.attackSource
  let resolving := s.pending.findSome? fun
    | .run _ src .. | .finishResolve src => some src
    | _ => none
  match s.pending with
  | .chooseFirstPlayer _ :: _ => ("first", none, none)
  | .chooseLoadout _ :: _ => ("loadout", none, none)
  | .priority _ _ :: _ =>
    if stack.isSome then ("respond", stack, none)
    else if (s.combat.map (·.step)) == some .reaction then ("reaction", attack, none)
    else ("priority", attack, none)
  | .defendPick _ :: _ => ("defend", attack, none)
  | .choosePitch p id _ _ cost :: _ =>
    ("pitch", some id, some ((s.poolOf p).resourceDeficit cost))
  | .choosePreventionPitch p :: .arcaneDamage _ _ damage (.pay effect) _ :: _ =>
    ("preventionPitch", damage.damageSource.map Prod.snd,
      some (preventionResourceCost effect - (s.poolOf p).totalEnergy))
  | .choosePreventionPitch p :: .payEffectResources payment :: _ =>
    ("effectPitch", some payment.source, some (payment.amount - (s.poolOf p).totalEnergy))
  | .choosePreventionPitch _ :: _ => ("pitch", none, none)
  | .chooseEffectPayment payment :: _ => ("effectPayment", some payment.source, some payment.amount)
  | .chooseMode _ id .. :: _ | .chooseModal _ id .. :: _ => ("mode", some id, none)
  | .chooseMay _ id .. :: _ => ("may", some id, none)
  | .chooseAttackRecipient _ id _ :: _ => ("attackTarget", some id, none)
  | .choosePlayHero _ id .. :: _ | .choosePlayWeapon _ id .. :: _
  | .choosePlayObject _ id .. :: _ => ("target", some id, none)
  | .chooseOptionalPlayCost _ id .. :: _ => ("optionalCost", some id, none)
  | .chooseVariableResources _ id .. :: _ => ("variableCost", some id, none)
  | .chooseGraveyardCost _ id .. :: _ => ("graveCost", some id, none)
  | .chooseHandCardCost _ id .. :: _ => ("handCost", some id, none)
  | .choosePermanentCost _ id _ _ _ remaining _ _ :: _ =>
    ("permanentCost", some id, some remaining)
  | .chooseHandToDeck _ pos :: _ =>
    (if pos == .bottom then "handToBottom" else if pos == .top then "handToTop" else "handToDeck",
      resolving, none)
  | .chooseDiscard p remaining .. :: _ =>
    ("discard", resolving, if p == observer then some remaining else none)
  | .chooseShuffleCards .. :: _ => ("selection", resolving, none)
  | .chooseOpt .. :: _ => ("opt", resolving, none)
  | .chooseArsenal _ :: _ => ("arsenal", none, none)
  | .choosePitchOrder _ :: _ => ("pitchOrder", none, none)
  | .chooseTriggerStart _ :: _ => ("triggerStart", none, none)
  | .chooseTriggerOrder .. :: _ => ("triggerOrder", none, none)
  | .chooseTriggerGraveyard _ _ trigger remaining _ _ :: _ =>
    ("triggerTarget", some trigger.source, some remaining)
  | .chooseReplacement _ .prevention _ _ :: .arcaneDamage _ _ damage _ _ :: _ =>
    let amount := match damage.event with | .damage _ _ n _ => some n | _ => none
    ("prevention", damage.damageSource.map Prod.snd, amount)
  | .chooseReplacement .. :: _ => ("replacement", none, none)
  | .chooseArcaneDamageOrder _ _ source _ :: _ => ("damageOrder", some source, none)
  | _ => ("other", none, none)

private def zoneRow (s : GameState) (known : List (ObjId × CardId))
    (zone : Zone) (name : String) (visible : VisibleZone) : String :=
  let data := match visible with
    | .countOnly count => [toString count, ""]
    | .entries entries =>
      let labels := (visibleObjects s zone visible).map fun entry =>
        (entry.map fun (id, obj) => toString id.n ++ ":" ++
          ((shownCard known obj).map (·.val)).getD "?").getD "-"
      [toString entries.length, String.intercalate " " labels]
  String.intercalate "\t" (["z", name] ++ data)

private def combatLinkRows (s : GameState) (viewer : PlayerId) : List String :=
  let publicIds := (visibleObjects s .combatChain (viewZone viewer s .combatChain)).filterMap
    (fun entry => entry.map Prod.fst)
  let visibleId (id : Option ObjId) :=
    (id.filter publicIds.contains).map (toString ∘ (·.n)) |>.getD "-"
  (s.combat.toList.flatMap (·.links)).map fun link =>
    let blocks := link.defending.filter publicIds.contains |>.map (toString ∘ (·.n))
    String.intercalate "\t" ["l", toString link.linkId.n, toString link.attacker.n,
      toString link.defender.n, visibleId link.attack, visibleId link.attackSource,
      String.intercalate " " blocks]

private def resultName (p : PlayerId) : Option GameResult → String
  | some (.won players) => if players.contains p then "win" else "loss"
  | some (.draw _) => "draw"
  | none => "-"

private def fillerIndex (actions : List Action) : Nat := actions.length

private def fillDeck (p : PlayerId) : Nat → GameState → Option GameState
  | 0, _ => none
  | n + 1, s =>
    if loadoutCanFinish s p then some s
    else do
      let action ← (legalFrameActions s).find? fun action =>
        action.actor == .player p && match action.kind with | .loadoutToDeck _ => true | _ => false
      let next ← (step 2048 s action).toOption
      fillDeck p n next.1

private def canFill (s : GameState) (p : PlayerId) : Bool :=
  s.pending.head? == some (.chooseLoadout p) && !loadoutCanFinish s p

/-- Submit an index in the requesting player's current list of legal actions. -/
def browserDuelMove (duel : BrowserDuel) (seat index : UInt32) : Option BrowserDuel := do
  if seat ≥ 2 then none else do
    let p : PlayerId := ⟨seat.toNat⟩
    let s := duel.game
    let actions := legalActionsFor p s
    if index.toNat == fillerIndex actions && canFill s p then
      let count := match s.config.format.spec.deckSize with | .exact n | .atLeast n => n
      let next ← fillDeck p (count + 1) s
      return { duel with game := next }
    else
      let action ← actions[index.toNat]?
      let next ← (step 2048 s action).toOption
      chance 16 { duel with game := next.1 }

/-- Encode the requesting player's board projection and legal controls for a browser duel. -/
def browserDuelView (duel : BrowserDuel) (seat : UInt32) : String :=
  if seat ≥ 2 then "" else
    let s := duel.game
    let p : PlayerId := ⟨seat.toNat⟩
    let q : PlayerId := ⟨1 - p.n⟩
    let assets := s.poolOf p
    let actions := legalActionsFor p s
    let playerField (id : Option PlayerId) := (id.map (toString ∘ (·.n))).getD "-"
    let acting := match (legalFrameActions s).head?.map (·.actor) with
      | some (.player who) => some who
      | _ => none
    let phase := match s.phase with
      | .setup => "setup" | .startPhase => "startPhase"
      | .actionPhase => "actionPhase" | .endPhase => "endPhase"
    let header := String.intercalate "\t" ["v", phase, toString s.turn,
      playerField s.active, playerField acting, toString (s.lifeOf p), toString (s.lifeOf q),
      toString assets.resources, toString assets.actionPoints, toString assets.chi, resultName p s.result]
    let namedZones : List (String × ZoneKind) := [
      ("hero", .hero), ("head", .head), ("chest", .chest), ("arms", .arms), ("legs", .legs),
      ("weapon", .weapon), ("permanent", .permanent), ("deck", .deck), ("hand", .hand),
      ("arsenal", .arsenal), ("pitch", .pitch), ("graveyard", .graveyard),
      ("banished", .banished), ("inventory", .inventory), ("soul", .soul)]
    let named := ([(p, "self"), (q, "opponent")].flatMap fun (who, side) =>
      namedZones.map fun (name, kind) => (side ++ "." ++ name, Zone.player who kind)) ++
      [("chain", .combatChain), ("stack", .stack)]
    let zones := named.map fun (name, zone) => (name, zone, viewZone p s zone)
    let visibleCards := zones.flatMap fun (_, zone, visible) =>
      (visibleObjects s zone visible).filterMap fun entry => do
        let (id, obj) ← entry
        let card ← obj.kind.cardId?
        return (id, card)
    let known := (view p s).selectionChoices ++ visibleCards
    let combat := s.combat.map fun chain =>
      let (attack, defense) := match chain.activeLink? with
        | some link => (toString (linkAttackPower s link), toString (linkTotalDefense s link))
        | none => ("-", "-")
      String.intercalate "\t" ["c", attack, defense, combatStepName chain.step]
    let (decisionKind, subject, amount) := decisionPreview s p
    let decision := String.intercalate "\t" (["q", decisionKind] ++ subjectFields s visibleCards subject ++
      [amount.map toString |>.getD "-"])
    let moves := actions.zipIdx.map fun (action, index) =>
      let (kind, obj, info) := actionPreview s action.kind
      let id := (obj.map (toString ∘ (·.n))).getD "-"
      let card := ((obj.bind fun id => known.lookup id).map (·.val)).getD "-"
      String.intercalate "\t" ["a", toString index, kind, id, card, info]
    let fill := if canFill s p then ["a\t" ++ toString (fillerIndex actions) ++ "\tfill\t-\t-\t"] else []
    String.intercalate "\n" ([header, decision] ++ combat.toList ++ combatLinkRows s p ++
      (zones.map fun (name, zone, visible) => zoneRow s known zone name visible) ++ moves ++ fill)

end FabDriver

end

module

import FabTest.CruSimulationFixtures
import FabCards.MON
meta import FabTest.CruSimulationFixtures
meta import FabCards.MON

/-! # Monarch Shadow Brute rule simulations -/

namespace FabTest.MonBruteDebtSimulations

open Fab FabTest.CruSimulationFixtures

private def table (cards : List CardDef) (life : Int := 20) : GameState :=
  let base : GameState :=
    { config := GameConfig.ccDuel, cards := ⟨cards⟩, turn := 2, active := some payer
      turnOrder := [payer, opponent], phase := .actionPhase, pending := [.priority payer 0] }
  ((base.setLife payer life).setLife opponent 20).setPool payer { resources := 5, actionPoints := 2 }

private def strike (name : String) (power : Int) (cost : Nat := 0)
    (defense : Option Int := none) (debt : Bool := true) : CardDef :=
  { id := ⟨name⟩
    front := { name, types := [.action], subtypes := [.attack], power := some power,
               cost := some { actionPoints := 1, resources := cost }, defense
               keywords := if debt then [.bloodDebt] else [] } }

private def play (id : ObjId) : Action := ⟨.player payer, .playCard id⟩

private def damage (state : GameState) : Option GameState :=
  runActions state (⟨.player opponent, .defendDone⟩ :: (passBoth ++ passBoth))

private def runEffect (state : GameState) (ctrl : PlayerId) (source : ObjId) (effects : List Effect) :
    Option GameState :=
  ((advance 64 { state with pending := .run ctrl source false [] effects :: state.pending } []).toOption).map Prod.fst

private def atEnd (state : GameState) (turnPlayer : PlayerId) : Option GameState :=
  (microStep { state with pending := [.endPhaseStart turnPlayer] }).map Prod.fst

private def addModifier (state : GameState) (source target : ObjId)
    (op : EffectOp) (duration : Duration := .thisTurn) : GameState :=
  let effect : ContinuousEffect :=
    { id := state.nextTimestamp, source, controller := payer, target := .obj target, op, duration
      timestamp := ⟨state.nextTimestamp⟩ }
  { state with activeEffects := effect :: state.activeEffects, nextTimestamp := state.nextTimestamp + 1 }

private def qualifyingEntry (state : GameState) (owner : PlayerId) (events : List Event) : Bool :=
  events.any fun
    | .moved old _ _ (.player player .banished) =>
      owner == player && (objEffectivePower state old).any (fun power => 6 ≤ power)
    | _ => false

-- MON119–MON120. Bind the phase-limited continuous effect to cards the hero
-- owns. The triggering history survives the qualifying card leaving banishment.
private def suppressDebt (state : GameState) (hero : ObjId) : GameState :=
  if state.phase != .endPhase || !state.banishedSixPowerThisTurn.contains payer then state else
    state.objects.toList.foldl (fun board (key, obj) =>
      if obj.owner == payer && obj.kind.phys?.isSome then
        addModifier board hero ⟨key⟩ (.loseKeyword .bloodDebt)
      else board) state

private def heroScenario (life power adjustment : Int) (otherOwner : Bool) : Option Bool := do
  let hero : CardDef :=
    { id := ⟨"simulation-debt-hero"⟩
      front := { name := "Test debt hero", types := [.hero], life := some life
                 intellect := some 4, subtypes := if life == 20 then [Subtype.young] else [] } }
  let debt := strike "Test debt in banishment" 5
  let qualifying := strike "Test power before a move" power 0 none false
  let (withHero, heroId) ← placeCard (table [hero, debt, qualifying] life) payer .hero hero
  let (withDebt, ourDebt) ← placeCard withHero payer .banished debt
  let (withHand, heldDebt) ← placeInHand withDebt payer debt
  let (withHidden, hiddenId) ← placeCard withHand payer .banished debt
  let hidden := updateSingleObject withHidden hiddenId (fun obj => { obj with faceDown := true })
  let (withOpposingDebt, otherDebt) ← placeCard hidden opponent .banished debt
  let owner := if otherOwner then opponent else payer
  let (setup, source) ← placeCard withOpposingDebt owner .graveyard qualifying
  let adjusted := addModifier setup heroId source (.addPower adjustment)
  let (banished, moved, events) ← banishOne adjusted source
  let qualifies := qualifyingEntry adjusted payer events
  let observed := { banished with banishedSixPowerThisTurn := if qualifies then [payer] else [] }
  let (returned, _) ← moveRuleObj observed moved (.player owner .deck) .top true
  let withoutSuppression ← atEnd returned payer
  let duringAction := suppressDebt returned heroId
  let effect := suppressDebt { returned with phase := .endPhase } heroId
  let ours ← atEnd effect payer
  let theirs ← atEnd effect opponent
  let cleared := { (ours.expireEffects .thisTurn) with banishedSixPowerThisTurn := [], turn := ours.turn + 2 }
  let next ← atEnd cleared payer
  let expected := !otherOwner && 6 ≤ power + adjustment
  return qualifies == expected && bloodDebtCount returned payer == 1 &&
    (duringAction.characteristics ourDebt).any (·.keywords.contains .bloodDebt) &&
    (duringAction.characteristics heldDebt).any (·.keywords.contains .bloodDebt) &&
    (effect.characteristics otherDebt).any (·.keywords.contains .bloodDebt) &&
    (ours.characteristics ourDebt).any (·.keywords.contains .bloodDebt) == !expected &&
    (ours.characteristics heldDebt).any (·.keywords.contains .bloodDebt) == !expected &&
    withoutSuppression.lifeOf payer == life - 1 && ours.lifeOf payer == (if expected then life else life - 1) &&
    theirs.lifeOf opponent == 19 && next.lifeOf payer == ours.lifeOf payer - 1

#guard [40, 20].all fun life =>
  heroScenario life 6 0 false == some true && heroScenario life 5 1 false == some true &&
  heroScenario life 6 (-1) false == some true && heroScenario life 7 0 true == some true

-- MON121 checks the value at resolution of the attack trigger. The rest of
-- the weapon attack uses its native once-per-turn activation and combat frames.
private def flailScenario (count prevention : Nat) (removeBeforeResolution : Bool) : Option Bool := do
  let flail : CardDef :=
    { id := ⟨"simulation-self-damaging-flail"⟩
      front := { name := "Test flail", types := [.weapon], subtypes := [.flail, .twoHanded], power := some 6
                 abilities := [.activated .action true { resources := 2 } [] none false
                   { body := .prim .weaponAttack }] } }
  let barrier : CardDef :=
    { id := ⟨"simulation-physical-damage-barrier"⟩
      front := { name := "Test armor with arcane barrier", types := [.equipment], subtypes := [.chest]
                 keywords := [.arcaneBarrier 3] } }
  let debt := strike "Test flail debt" 5
  let ordinary := strike "Test flail ordinary" 6 0 none false
  let (withWeapon, weapon) ← placeCard (table [flail, barrier, debt, ordinary]) payer .weapon flail
  let (withGear, _) ← placeCard withWeapon payer .chest barrier
  let (withHidden, hiddenId) ← placeCard withGear payer .banished debt
  let hidden := updateSingleObject withHidden hiddenId (fun obj => { obj with faceDown := true })
  let (withOrdinary, _) ← placeCard hidden payer .banished ordinary
  let (withOther, _) ← placeCard withOrdinary opponent .banished debt
  let ready ← (List.range count).foldlM (fun board _ =>
    (placeCard board payer .banished debt).map Prod.fst) withOther
  let shield := (execPrim ready payer weapon [] (.preventNextDamage .controller (.const prevention) .thisTurn)).1
  let swing : Action := ⟨.player payer, .attackWeapon weapon⟩
  let attacking ← runActions shield (swing :: passBoth)
  let current ← if removeBeforeResolution then do
    let target ← (attacking.zone (.player payer .banished)).head?
    (moveRuleObj attacking target (.player payer .graveyard)).map Prod.fst
    else some attacking
  let amount := 6 - (bloodDebtCount current payer : Int)
  let withSelfDamage ← runEffect current payer weapon [.prim (.dealDamage .physical .controller (.const amount))]
  let defending ← runActions withSelfDamage passBoth
  let link ← defending.combat.bind CombatChain.activeLink?
  let injured ← damage defending
  let resolved ← runActions injured passBoth
  let closed ← runActions resolved passBoth
  let counted := count - (if removeBeforeResolution then 1 else 0)
  return bloodDebtCount current payer == counted && linkAttackPower defending link == 6 &&
    attacking.lifeOf payer == 20 &&
    defending.lifeOf payer == 20 - ((6 - counted - prevention : Nat) : Int) &&
    defending.lifeOf opponent == 20 && injured.lifeOf opponent == 14 &&
    (closed.poolOf payer).resources == 3 && (closed.poolOf payer).actionPoints == 1 &&
    !(legalActions closed).contains swing

#guard flailScenario 0 0 false == some true
#guard flailScenario 2 1 true == some true
#guard flailScenario 6 0 false == some true
#guard flailScenario 8 0 false == some true

-- MON122 binds the qualifying move to an optional destruction. The same
-- equipment can defend normally and lose one defense through Battleworn.
private def bootsScenario (owner : PlayerId) (eligible accept activeTurn : Bool) : Option Bool := do
  let boots : CardDef :=
    { id := ⟨"simulation-debt-boots"⟩
      front := { name := "Test debt boots", types := [.equipment], subtypes := [.legs],
                 defense := some 1, keywords := [.battleworn] } }
  let offering := strike "Test boots offering" (if eligible then 5 else 6)
  let (equipped, source) ← placeCard (table [boots, offering]) payer .legs boots
  let (withOffering, card) ← placeCard equipped owner .graveyard offering
  let adjusted := addModifier withOffering source card (.addPower (if eligible then 1 else -1))
  let (banished, _, events) ← banishOne adjusted card
  let matching := qualifyingEntry adjusted payer events
  let ready := { banished with active := some (if activeTurn then payer else opponent) }
  let result ← if matching then do
    let prompt ← runEffect ready payer source
      [.may (.prim (.destroy .self_)) (.prim (.gainAP .controller (.const 1)))]
    runActions prompt [⟨.player payer, .pickMay accept⟩]
    else some ready
  let (defending, defendingBoots) ← moveRuleObj equipped source .combatChain
  let (worn, _) := applyEquipmentWear defending defendingBoots
  let destroyed := owner == payer && eligible && accept
  return matching == (owner == payer && eligible) &&
    (result.zone (.player payer .legs)).isEmpty == destroyed &&
    (result.zone (.player payer .graveyard)).length == (if destroyed then 1 else 0) &&
    (result.poolOf payer).actionPoints == (if destroyed && activeTurn then 3 else 2) &&
    (worn.zone (.player payer .legs)) == [defendingBoots] &&
    (worn.characteristics defendingBoots).any (·.defense == some 0)

#guard bootsScenario payer true true true == some true
#guard bootsScenario payer true false true == some true
#guard bootsScenario payer true true false == some true
#guard bootsScenario payer false true true == some true
#guard bootsScenario opponent true true true == some true

-- MON123, MON144–MON146 share a turn history condition. Only MON123 creates a
-- zone permission, while the other three require the history for any origin.
private def entryScenario (attack : CardDef) (permissionCard : Bool) : Option Bool := do
  let power ← attack.front.power
  let cost ← attack.front.cost.map (·.resources)
  let offering := strike "Test other history enabler" 6
  let (withHand, inHand) ← placeInHand (table [attack, offering]) payer attack
  let (withDeck, toBanish) ← placeCard withHand payer .deck (if permissionCard then attack else offering)
  let (withCandidate, supplied) ← if permissionCard then some (withDeck, toBanish) else
    placeCard withDeck payer .banished attack
  let condition := Condition.banishedSixPowerThisTurn
  let allow (state : GameState) (id : ObjId) :=
    addModifier state id id (.allowBanishedPlay none)
  let early := if permissionCard then withCandidate else allow withCandidate supplied
  let hiddenBanish := (execPrim early payer inHand [] (.banishTopDeck .controller 1 true)).1
  let (publicOrigin, exposed) ← moveRuleObj early toBanish (.player payer .graveyard)
  let (byOpponent, _, _) ← banishOne publicOrigin exposed true (some opponent)
  let banished := (execPrim early payer inHand [] (.banishTopDeck .controller 1 false)).1
  let [fromDeck] ← some ((banished.zone (.player payer .banished)).take 1) | none
  let id := if permissionCard then fromDeck else supplied
  let qualifies := evalCondition banished payer id false condition
  let ready := if permissionCard && qualifies then allow banished id else banished
  let faceDown := updateSingleObject ready id (fun obj => { obj with faceDown := true })
  let expired := { ready.expireEffects .thisTurn with banishedSixPowerThisTurn := [], turn := ready.turn + 1 }
  let opposingHistory := { early with banishedSixPowerThisTurn := [opponent] }
  let defending ← runActions ready (play id :: (passBoth ++ passBoth))
  let done ← damage defending
  let (removed, _) ← moveRuleObj ready fromDeck (.player payer .deck) .top false
  return qualifies && id != inHand &&
    byOpponent.banishedSixPowerThisTurn == [payer] &&
    (legalActions early).contains (play inHand) == permissionCard &&
    (legalActions opposingHistory).contains (play inHand) == permissionCard &&
    (legalActions hiddenBanish).contains (play inHand) == permissionCard &&
    (legalActions expired).contains (play inHand) == permissionCard &&
    (permissionCard || !(legalActions early).contains (play supplied)) &&
    (legalActions ready).contains (play id) && (legalActions ready).contains (play inHand) &&
    !(legalActions faceDown).contains (play id) && !(legalActions expired).contains (play id) &&
    evalCondition removed payer inHand false condition &&
    (legalActions removed).contains (play inHand) && (defending.poolOf payer).resources == 5 - cost &&
    done.lifeOf opponent == 20 - power

#guard entryScenario (strike "Test history play" 6 3 none) true == some true
#guard [FabCards.MON.MON_144_R, FabCards.MON.MON_145_Y, FabCards.MON.MON_146_B].all fun card =>
  entryScenario card false == some true

-- MON124 redirects a move that the normal interpreter would send to the
-- graveyard. Exercise discard and combat close using their original snapshots.
private def replaceToBanish (before : GameState) (old : ObjId) (events : List Event) : Option GameState := do
  let owner ← (before.obj? old).map (·.owner)
  if events.any (fun
    | .moved fromId _ _ (.player player .graveyard) => fromId == old && player == owner
    | _ => false) then
    (banishOne before old false).map Prod.fst
  else none

private def markScenario : Option Bool := do
  let mark := strike "Test graveyard replacement attack" 6 2 (some 3)
  let (ready, card) ← placeInHand (table [mark]) payer mark
  let (_, _, discarded) ← discardOne ready payer card
  let discardedBanish ← replaceToBanish ready card discarded
  let attacking ← runActions ready (play card :: (passBoth ++ passBoth))
  let link ← attacking.combat.bind CombatChain.activeLink?
  let source ← link.attack
  let hit ← damage attacking
  let resolved ← runActions hit passBoth
  let close := (closeCombatChainStep resolved).2
  let attackBanish ← replaceToBanish resolved source close
  let cleaned ← runEffect attackBanish payer source [.prim .closeCombatChain]
  let lifeAfterDiscard ← atEnd discardedBanish payer
  let lifeAfterCombat ← atEnd cleaned payer
  return hit.lifeOf opponent == 14 && cleaned.combat.isNone &&
    (discardedBanish.zone (.player payer .hand)).isEmpty &&
    (cleaned.zone (.player payer .graveyard)).isEmpty &&
    (discardedBanish.zone (.player payer .graveyard)).isEmpty &&
    lifeAfterDiscard.lifeOf payer == 19 && lifeAfterCombat.lifeOf payer == 19

#guard markScenario == some true

private def sample (order : List ObjId) : Action := ⟨.chance, .shuffleOrder order⟩

private def chooseSearch (id : Option ObjId) : Action := ⟨.player payer, .pickShuffleCard id⟩

-- MON125 and MON138–MON140 classify the card actually discarded by the draw
-- and random discard sequence. Rewards differ in choice of zone and owner.
private def drawDiscardScenario (power : Int) (search qualifies takeCard fromOpponent : Bool) :
    Option Bool := do
  let attackBase := strike "Test draw then random discard" power (if search then 2 else 3)
  let sequence := Effect.seqL
    [.prim (.draw .controller (.const 1)), .prim (.discardRandom .controller (.const 1))]
  let attack := { attackBase with front := { attackBase.front with playEffect := some { body := sequence } } }
  let high := strike "Test drawn power six" 6 0 none false
  let low := strike "Test held power five" 5 0 none false
  let reward := strike "Test Blood Debt search result" 4
  let (withAttack, card) ← placeInHand (table [attack, high, low, reward]) payer attack
  let (withLow, lowId) ← placeInHand withAttack payer low
  let (withReward, rewardId) ← placeCard withLow payer .deck reward
  let (withNonmatch, nonmatch) ← placeCard withReward payer .deck low
  let (withDraw, _) ← placeCard withNonmatch payer .deck high
  let (ready, rival) ← placeCard withDraw opponent .graveyard reward
  let announcing ← runActions ready [play card]
  let waiting ← runActions announcing passBoth
  let [drawn, held] ← some (waiting.zone (.player payer .hand)) | none
  let order := if qualifies then [drawn, held] else [held, drawn]
  let (discarded, events) ← (step 64 waiting (sample order)).toOption
  let [discardedId] ← some (events.filterMap fun
    | .discarded player id => if player == payer then some id else none
    | _ => none) | none
  let earnsReward := (discarded.objectFace? discardedId).any (cardFaceMatches { minPower := some 6 })
  let link ← discarded.combat.bind CombatChain.activeLink?
  let source ← link.attack
  let result ← if !earnsReward then some discarded else
    if search then do
      let choosing ← runEffect discarded payer source
        [.prim (.searchDeck .controller { keywords := [.bloodDebt] } (some 1) .banished true none)]
      if !(legalActions choosing).contains (chooseSearch (some rewardId)) ||
          (legalActions choosing).contains (chooseSearch (some nonmatch)) then none else
        let choices := if takeCard then [chooseSearch (some rewardId), chooseSearch none] else [chooseSearch none]
        let shuffling ← runActions choosing choices
        runActions shuffling [sample ((shuffling.zone (.player payer .deck)).reverse)]
    else do
      let selected := if fromOpponent then rival else discardedId
      let owner := if fromOpponent then opponent else payer
      if !(discarded.zone (.player owner .graveyard)).contains selected then none else
        runEffect discarded payer source [.prim (.banish (.declared selected) false)]
  let defending ← runActions result passBoth
  let hit ← damage defending
  let debt ← atEnd hit payer
  let ownReward := qualifies && (if search then takeCard else !fromOpponent)
  return held == lowId && (waiting.cardDefOf? drawn).any (·.id == high.id) &&
    (step 64 waiting (sample [held, held])).isOk == false && earnsReward == qualifies &&
    (result.zone (.player payer .banished)).length == (if ownReward then 1 else 0) &&
    (result.zone (.player opponent .banished)).length == (if qualifies && !search && fromOpponent then 1 else 0) &&
    (result.zone (.player payer .deck)).length == (if search && ownReward then 1 else 2) &&
    hit.lifeOf opponent == 20 - power &&
    debt.lifeOf payer == (if search && ownReward then 19 else 20)

#guard drawDiscardScenario 6 true true true false == some true
#guard drawDiscardScenario 6 true true false false == some true
#guard drawDiscardScenario 6 true false false false == some true
#guard [8, 7, 6].all fun power =>
  drawDiscardScenario power false true false false == some true &&
  drawDiscardScenario power false true false true == some true &&
  drawDiscardScenario power false false false true == some true

end FabTest.MonBruteDebtSimulations

module

import FabCards.PEN
import FabCards.HVY
import FabTest.CruSimulationFixtures
meta import FabCards.PEN
meta import FabCards.HVY
meta import FabTest.CruSimulationFixtures

namespace FabTest.PenAndHvyWagers

open Fab FabCards FabTest.CruSimulationFixtures

private def attackCard : CardDef := {
  id := ⟨"Wager fixture attack"⟩
  front := {
    name := "Wager fixture attack", types := [.action], subtypes := [.attack]
    power := some 3, cost := some { actionPoints := 1 } } }

private def board (cards : List CardDef) : GameState :=
  let s : GameState := {
    config := .ccDuel, cards := ⟨attackCard :: DYN.DYN_243 :: cards⟩, turn := 4, active := some payer
    phase := .actionPhase, turnOrder := [payer, opponent], pending := [.priority payer 0] }
  ((s.setLife payer 40).setLife opponent 40).setPool payer { resources := 5, actionPoints := 1 }

private def act (kind : ActionKind) : Action := ⟨.player payer, kind⟩

private def execute (s : GameState) (source : ObjId) (effect : Effect) : Option GameState :=
  let pending := .run payer source false [] [effect] :: .flushTriggers :: s.pending
  ((advance 96 { s with pending } []).toOption).map Prod.fst

private def ante (amount : Nat) (modes : List Nat) (gain : Nat) : Option Bool := do
  let card := HVY.HVY_103_B
  let (s, reserved) ← placeInHand (board [card, HVY.HVY_240, TCC.TCC_107]) payer card
  let (s, attack) ← addObject s .combatChain {
    kind := .card ⟨s.nextId⟩ attackCard.id, owner := payer, controller := payer, timestamp := ⟨0⟩ }
  let link : ChainLink := {
    linkId := ⟨8⟩, attacker := payer, defender := opponent, attack := some attack
    attackLki := captureLki s attack payer }
  let s := { s with combat := some { step := .reaction, links := [link] } }
  let x ← runActions s [act (.playCard reserved)]
  let choosing ← runActions x [act (.pickVariableResources (some amount))]
  let first ← modes.head?
  let picked ← runActions choosing [act (.pickMode first)]
  let distinct := if modes.length > 1 then !(legalActions picked).contains (act (.pickMode first)) else true
  let paid ← runActions picked (modes.drop 1 |>.map (fun mode => act (.pickMode mode)))
  let resolved ← runActions paid passBoth
  let result ← resolved.combat.bind CombatChain.activeLink?
  return card.wfBool && distinct && (paid.poolOf payer).resources == 5 - amount &&
    result.pendingWagers.length == (modes.filter (· != 3)).length &&
    linkAttackPower resolved result == 3 + gain

private def cheat (discard : Bool) : Option Bool := do
  let card := PEN.PEN_169_R
  let (s, held) ← placeInHand (board [card]) payer card
  let (s, payment) ← placeInHand s payer attackCard
  let (s, next) ← placeInHand s payer attackCard
  let prepared ← runActions s (act (.playCard held) :: passBoth)
  let attacked ← runActions prepared [act (.playCard next)]
  let id ← (attacked.zone .stack).head?
  let info ← attacked.layerMeta.get? id.n
  let prize := WagerPrize.tokens [DYN.DYN_243.id]
  let offered ← execute prepared id (.prim (.awardWager id opponent payer prize))
  let selected ← runActions offered [act (.pickMode (if discard then 1 else 0))]
  let finished ← if discard then runActions selected [act (.pickDiscardCard payment)] else some selected
  return card.wfBool && info.attackPowerBonus == 3 &&
    info.attackAbilities.any (fun | .triggered .onAttack .. => true | _ => false) &&
    (finished.locate payment).isNone == discard &&
    controlledPermanentCount finished payer DYN.DYN_243.id == (if discard then 1 else 0) &&
    controlledPermanentCount finished opponent DYN.DYN_243.id == (if discard then 0 else 1)

private def talk : Option Bool := do
  let card := HVY.HVY_136_B
  let beginning := (board [card, TCC.TCC_105]).setLife opponent 80
  let (s, source) ← placeInHand beginning payer card
  let offered ← runActions s (act (.playCard source) :: passBoth)
  let chosen ← runActions offered [act (.pickMode 2), act (.pickMode 3), act (.pickMode 0)]
  let deal (kind : DamageKind) (amount : Int) := Effect.prim (.dealDamage kind (.seated opponent) (.const amount))
  let arcane ← execute chosen source (deal .arcane 13)
  let insufficient ← execute arcane source (deal .physical 11)
  let sufficient ← execute insufficient source (deal .physical 13)
  let done ← resolveSingleTrigger sufficient
  let repeated ← execute done source (deal .physical 12)
  return card.wfBool && insufficient.pendingTriggers.isEmpty &&
    insufficient.delayedTriggers.any (·.watch == .nextHeroPhysicalDamageAtLeastThisTurn s.turn 12) &&
    done.delayedTriggers.isEmpty && controlledPermanentCount done payer TCC.TCC_105.id == 12 &&
    repeated.pendingTriggers.isEmpty && controlledPermanentCount repeated payer TCC.TCC_105.id == 12

private def powerReplacement (wear : Bool) : Option Bool := do
  let growing := PEN.PEN_218_R
  let equipment := HVY.HVY_053
  let card := if wear then attackCard else growing
  let (s, attack) ← addObject (board [growing, equipment]) .combatChain {
    kind := .card ⟨0⟩ card.id, owner := payer, controller := payer, timestamp := ⟨0⟩ }
  let (s, gear) ← addObject s .combatChain {
    kind := .card ⟨1⟩ equipment.id, owner := opponent, controller := opponent, timestamp := ⟨1⟩ }
  let link : ChainLink := {
    linkId := ⟨8⟩, attacker := payer, defender := opponent, attack := some attack
    attackLki := captureLki s attack payer, defending := if wear then [gear] else [] }
  let s := { s with combat := some { step := .reaction, links := [link] } }
  let gain (state : GameState) (amount : Int) :=
    applyChainLinkMod state payer attack [] .self_ (.addPower (.const amount)) .thisChainLink
  let beforehand := gain s 2
  let prepared ← if wear then do
    let [(trigger, false)] := defendingCardTriggers beforehand opponent gear | none
    execute beforehand gear trigger.effect
    else some beforehand
  let ignored := gain (gain prepared 0) (-1)
  let once := gain ignored 1
  let twice := gain once 2
  let onceLink ← once.combat.bind CombatChain.activeLink?
  let twiceLink ← twice.combat.bind CombatChain.activeLink?
  let counters := updateSingleObject twice attack (·.addCounterVal .plusOnePower 1)
  let persistent : ContinuousEffect := {
    id := twice.nextTimestamp, source := attack, controller := payer, target := .obj attack
    op := .addPower 2, duration := .thisTurn, timestamp := ⟨twice.nextTimestamp⟩ }
  let modified := { twice with activeEffects := twice.activeEffects ++ [persistent] }
  return onceLink.powerBonus == (if wear then 1 else 4) &&
    twiceLink.powerBonus == (if wear then 3 else 7) &&
    twiceLink.pendingPowerGainReductions.isEmpty &&
    linkAttackPower counters twiceLink == linkAttackPower twice twiceLink + 1 &&
    linkAttackPower modified twiceLink == linkAttackPower twice twiceLink + (if wear then 2 else 3)

private def competingPower (reduceFirst : Bool) (kind : Nat) : Option Bool := do
  let card := PEN.PEN_218_R
  let gear := HVY.HVY_053
  let (s, attack) ← addObject (board [card, gear]) .combatChain {
    kind := .card ⟨0⟩ card.id, owner := payer, controller := payer, timestamp := ⟨0⟩ }
  let (s, source) ← addObject s .combatChain {
    kind := .card ⟨1⟩ gear.id, owner := opponent, controller := opponent, timestamp := ⟨1⟩ }
  let link : ChainLink := {
    linkId := ⟨8⟩, attacker := payer, defender := opponent, attack := some attack,
    attackLki := captureLki s attack payer, defending := [source] }
  let before := { s with combat := some { step := .reaction, links := [link] } }
  let [(trigger, false)] := defendingCardTriggers before opponent source | none
  let ready ← execute before source trigger.effect
  let wagerBonus : ContinuousEffect := {
    id := 12, source := ⟨77⟩, controller := payer, target := .player payer
    op := .nextWagerPower 1 true none, timestamp := ⟨12⟩ }
  let ready := if kind == 2 then { ready with activeEffects := [wagerBonus] } else ready
  let gain : Effect := match kind with
    | 0 => .grant .self_ (.addPower (.const 1)) .thisChainLink
    | 1 => .grant (.liveAttacks .any false) (.addPower (.const 1)) .thisTurn
    | _ => .prim (.wager .currentAttack .draw)
  let offering ← execute ready attack gain
  let waiting ← offering.combat.bind CombatChain.activeLink?
  let resolved ← runActions offering [act (.pickMode (if reduceFirst then 1 else 0))]
  let updated ← resolved.combat.bind CombatChain.activeLink?
  return (legalActions offering).contains (act (.pickMode 0)) &&
    !(legalActions offering).contains ⟨.player opponent, .pickMode 0⟩ &&
    linkAttackPower offering waiting == 0 && updated.deferredContinuousPowerGains.isEmpty &&
    updated.pendingPowerGainReductions.isEmpty && linkAttackPower resolved updated == (if reduceFirst then 0 else 1)

private def doublingContinuous (legacyEncoding : Bool) : Option Bool := do
  let card := PEN.PEN_218_R
  let card := if legacyEncoding then { card with
    front := { card.front with abilities := [.static_ none .self_ (.addEachPowerGain 1)] } }
    else card
  let (s, target) ← placeCard (board [card]) payer .graveyard card
  let object ← s.obj? target
  let buff : ContinuousEffect := {
    id := 40, source := ⟨1⟩, controller := payer, target := .obj target,
    op := .addPower 2, duration := .thisTurn, timestamp := ⟨40⟩ }
  let suppress : ContinuousEffect := { buff with id := 41, op := .loseAllAbilities, timestamp := ⟨41⟩ }
  let added := recordCombatStatGain s { s with activeEffects := [buff] } []
  let grown := recordCombatStatGain added { added with activeEffects := [{ buff with op := .addPower 3 }] } []
  let lostAbility := recordCombatStatGain added { added with activeEffects := [buff, suppress] } []
  let stopped := recordCombatStatGain lostAbility { lostAbility with activeEffects := [] } []
  let reapplied := recordCombatStatGain stopped { stopped with activeEffects := [buff] } []
  return (evalCharacteristics [buff] object card.front target).power == some 3 &&
    objEffectivePower added target == some 3 && objEffectivePower grown target == some 5 &&
    objEffectivePower lostAbility target == some 3 &&
    objEffectivePower stopped target == some 0 && objEffectivePower reapplied target == some 2

private def doublingLiveAttack (requiresGoAgain : Bool) : Option Bool := do
  let card := PEN.PEN_218_R
  let (s, attack) ← placeCard (board [card]) payer .permanent card
  let (s, attack) ← moveObj s attack .combatChain
  let link : ChainLink := {
    linkId := ⟨8⟩, attacker := payer, defender := opponent, attack := some attack,
    attackLki := captureLki s attack payer, grantedKeywords := if requiresGoAgain then [.goAgain] else [] }
  let before := { s with combat := some { step := .reaction, links := [link] } }
  let buff : ContinuousEffect := {
    id := 40, source := ⟨1⟩, controller := payer, target := .liveAttacks .any,
    op := if requiresGoAgain then .addPowerWithKeyword .goAgain 1 else .addPower 1
    duration := .thisTurn, timestamp := ⟨40⟩ }
  let added := recordCombatStatGain before { before with activeEffects := [buff] } []
  let stopped := recordCombatStatGain added { added with activeEffects := [] } []
  let reapplied := recordCombatStatGain stopped { stopped with activeEffects := [buff] } []
  return linkAttackPower added link == 2 && linkAttackPower stopped link == 0 && linkAttackPower reapplied link == 1

private def gauntletsContinuous : Option Bool := do
  let equipment := HVY.HVY_053
  let (s, attack) ← addObject (board [equipment]) .combatChain {
    kind := .card ⟨0⟩ attackCard.id, owner := payer, controller := payer, timestamp := ⟨0⟩ }
  let (s, gear) ← addObject s .combatChain {
    kind := .card ⟨1⟩ equipment.id, owner := opponent, controller := opponent, timestamp := ⟨1⟩ }
  let link : ChainLink := {
    linkId := ⟨8⟩, attacker := payer, defender := opponent, attack := some attack,
    attackLki := captureLki s attack payer, defending := [gear] }
  let buff (stamp : Nat) (amount : Int) : ContinuousEffect := {
    id := stamp, source := ⟨17⟩, controller := payer, target := .obj attack,
    op := .addPower amount, duration := .thisTurn, timestamp := ⟨stamp⟩ }
  let before := { s with combat := some { step := .reaction, links := [link] }, activeEffects := [buff 4 1] }
  let [(trigger, false)] := defendingCardTriggers before opponent gear | none
  let prepared ← execute before gear trigger.effect
  let offered := { prepared with activeEffects := prepared.activeEffects ++ [buff 12 1, buff 10 2] }
  let applied := recordCombatStatGain prepared offered []
  let changed ← applied.combat.bind CombatChain.activeLink?
  let afterwards := { applied with activeEffects := applied.activeEffects.filter (·.id != 10) }
  let cleaned := recordCombatStatGain applied afterwards []
  let restored := recordCombatStatGain cleaned { cleaned with activeEffects := offered.activeEffects } []
  let restoredLink ← restored.combat.bind CombatChain.activeLink?
  let inflated := recordCombatStatGain prepared { prepared with activeEffects := [buff 4 2] } []
  let increased ← inflated.combat.bind CombatChain.activeLink?
  let piercing ← execute prepared attack
    (.grant (.liveAttacks .any false) (.grantKeyword (.piercing 1)) .thisTurn)
  let pierced ← piercing.combat.bind CombatChain.activeLink?
  let tiedBuff := { buff 12 2 with id := 13 }
  let tied := recordCombatStatGain prepared { prepared with
    activeEffects := prepared.activeEffects ++ [buff 12 1, tiedBuff] } []
  let decided ← runActions tied [act (.pickMode 1)]
  let chosen ← decided.combat.bind CombatChain.activeLink?
  return (legalActions tied).contains (act (.pickMode 0)) &&
    chosen.appliedContinuousPowerReductions == [(tiedBuff.powerGainKey, 1)] &&
    changed.appliedContinuousPowerReductions == [((⟨17⟩, ⟨10⟩, 20), 1)] &&
    changed.pendingPowerGainReductions.isEmpty && linkAttackPower applied changed == 6 &&
    restoredLink.appliedContinuousPowerReductions.isEmpty && linkAttackPower restored restoredLink == 7 &&
    increased.pendingPowerGainReductions.isEmpty && linkAttackPower inflated increased == 4 &&
    pierced.pendingPowerGainReductions.isEmpty && linkAttackPower piercing pierced == 4

private def gauntletsBeforeThreshold : Option Bool := do
  let gear := HVY.HVY_053
  let threshold : CardDef := {
    id := ⟨"Replacement threshold test attack"⟩
    front := { attackCard.front with
      name := "Replacement threshold test attack"
      abilities := [.static_ none .self_ (.addPowerAtThreshold 4 1)] } }
  let (s, attack) ← placeCard (board [gear, threshold]) payer .permanent threshold
  let (s, attack) ← moveObj s attack .combatChain
  let (s, armor) ← placeCard s opponent .arms gear
  let (s, armor) ← moveObj s armor .combatChain
  let link : ChainLink := {
    linkId := ⟨8⟩, attacker := payer, defender := opponent, attack := some attack
    attackLki := captureLki s attack payer, defending := [armor] }
  let original := { s with combat := some { step := .reaction, links := [link] } }
  let [(trigger, false)] := defendingCardTriggers original opponent armor | none
  let ready ← execute original armor trigger.effect
  let gain := Effect.grant .self_ (.addPower (.const 1)) .thisTurn
  let unopposed ← execute original attack gain
  let reduced ← execute ready attack gain
  let exact ← reduced.combat.bind CombatChain.activeLink?
  return linkAttackPower unopposed link == 5 && linkAttackPower reduced exact == 3 &&
    exact.pendingPowerGainReductions.isEmpty

private def gauntletsWeapon : Option Bool := do
  let equipment := HVY.HVY_053
  let weapon : CardDef := {
    id := ⟨"Power replacement test weapon"⟩
    front := { name := "Power replacement test weapon", types := [.weapon], power := some 2 } }
  let (s, source) ← placeCard (board [equipment, weapon]) payer .weapon weapon
  let (s, gear) ← placeCard s opponent .arms equipment
  let (s, gear) ← moveObj s gear .combatChain
  let snapshot := captureLki s source payer
  let (s, attack) ← addObject s .combatChain {
    kind := .attackProxy source (some snapshot), owner := payer, controller := payer, timestamp := ⟨0⟩ }
  let link : ChainLink := {
    linkId := ⟨8⟩, attacker := payer, defender := opponent, attack := some attack, attackSource := some source,
    attackLki := snapshot, defending := [gear] }
  let before := { s with combat := some { step := .reaction, links := [link] } }
  let [(trigger, false)] := defendingCardTriggers before opponent gear | none
  let ready ← execute before gear trigger.effect
  let reflected ← execute ready source (.grant .self_ (.addPower (.const 2)) .thisTurn)
  let waiting ← reflected.combat.bind CombatChain.activeLink?
  let improved ← execute reflected source (.grant .sourceWeaponAttacks (.addPower (.const 2)) .thisTurn)
  let exact ← improved.combat.bind CombatChain.activeLink?
  return waiting.pendingPowerGainReductions == [1] && linkAttackPower reflected waiting == 4 &&
    exact.pendingPowerGainReductions.isEmpty && linkAttackPower improved exact == 5 &&
    objEffectivePower improved source == some 4

private def ripple : Option Bool := do
  let card := HVY.HVY_209_B
  let instant : CardDef := {
    id := ⟨"Ripple fixture instant"⟩
    front := { name := "Ripple fixture instant", types := [.instant] } }
  let (s, held) ← placeInHand (board [card, instant, TCC.TCC_105]) payer card
  let (s, action) ← placeCard s payer .permanent attackCard
  let (s, immediate) ← placeCard s payer .permanent instant
  let prepared ← runActions s (act (.activateAbility held 0) :: passBoth)
  let effect := Effect.seqL [
    .prim (.createToken .controller DYN.DYN_243.id 2),
    .prim (.createToken .controller TCC.TCC_105.id 1) ]
  let actionMade ← execute prepared action effect
  let instantMade ← execute actionMade immediate effect
  return card.wfBool && (prepared.locate held).isNone &&
    controlledPermanentCount actionMade payer DYN.DYN_243.id == 1 &&
    controlledPermanentCount actionMade payer TCC.TCC_105.id == 0 &&
    controlledPermanentCount instantMade payer DYN.DYN_243.id == 3 &&
    controlledPermanentCount instantMade payer TCC.TCC_105.id == 1

private def rippleShield (actionCard : Bool) (rippleFirst : Option Bool := none) : Option Bool := do
  let instant : CardDef := {
    id := ⟨"Ripple shield test instant"⟩
    front := { name := "Ripple shield test instant", types := [.instant] } }
  let card := if actionCard then attackCard else instant
  let (s, source) ← placeCard (board [instant]) payer .permanent card
  let token := DYN.DYN_243.id
  let reduction : ContinuousEffect := {
    id := 9, source, controller := opponent, target := .player opponent,
    op := .reduceTokensFromActionEffects, timestamp := ⟨9⟩ }
  let bonus : ContinuousEffect := {
    id := 10, source, controller := payer, target := .player payer
    op := .addTokenCreation token 1, timestamp := ⟨10⟩ }
  let effects := [reduction] ++ rippleFirst.toList.map (fun _ => bonus)
  let ready := { s with activeEffects := effects }
  let shielded ← execute ready source (.prim (.preventNextDamage .controller (.const 1) .thisTurn none (some token)))
  let offering ← execute shielded ⟨999⟩ (.prim (.dealDamage .physical .controller (.const 1)))
  let hit ← match rippleFirst with
    | none => some offering
    | some first =>
      let player := if first then opponent else payer
      runActions offering [act (.pickReplacement (some player.n))]
  let expected := if !actionCard || rippleFirst == some false then 1 else 0
  return hit.lifeOf payer == ready.lifeOf payer && controlledPermanentCount hit payer token == expected

private def rippleOrdinary (rippleFirst : Bool) : Option Bool := do
  let (s, source) ← placeCard (board []) payer .permanent attackCard
  let token := DYN.DYN_243.id
  let bonus : ContinuousEffect := {
    id := 10, source, controller := payer, target := .player opponent,
    op := .addTokenCreation token 1, timestamp := ⟨10⟩ }
  let reduction : ContinuousEffect := {
    id := 11, source, controller := opponent, target := .player opponent,
    op := .reduceTokensFromActionEffects, timestamp := ⟨11⟩ }
  let ready := { s with activeEffects := [bonus, reduction] }
  let offered ← execute ready source (.prim (.createToken (.seated opponent) token 1))
  let done ← runActions offered [act (.pickMode (if rippleFirst then 1 else 0))]
  return controlledPermanentCount done opponent token == (if rippleFirst then 0 else 1)

private def rippleCopy (rippleFirst : Bool) : Option Bool := do
  let aura : CardDef := {
    id := ⟨"Ripple copy test aura"⟩
    front := { name := "Ripple copy test aura", types := [.action], subtypes := [.aura] } }
  let (s, source) ← placeCard (board [aura]) payer .permanent attackCard
  let (s, target) ← placeCard s payer .permanent aura
  let bonus : ContinuousEffect := {
    id := 20, source, controller := payer, target := .player payer,
    op := .addTokenCreationMatching { subtypes := [.aura] } 1, timestamp := ⟨20⟩ }
  let reduction : ContinuousEffect := {
    id := 21, source, controller := opponent, target := .player opponent,
    op := .reduceTokensFromActionEffects, timestamp := ⟨21⟩ }
  let ready := { s with activeEffects := [bonus, reduction] }
  let copy := Effect.prim (.transform (.copyPermanentAsToken { subtypes := [.aura] } (some target)))
  let offered ← execute ready source copy
  let done ← runActions offered [act (.pickMode (if rippleFirst then 1 else 0))]
  return controlledPermanentCount done payer aura.id == (if rippleFirst then 1 else 2)

private def rippleWager (rippleFirst doubleDown : Bool) : Option Bool := do
  let vigor := HVY.HVY_240
  let (s, source) ← placeCard (board [vigor]) payer .permanent attackCard
  let token := DYN.DYN_243.id
  let replacement (id : Nat) (controller : PlayerId) (op : EffectOp) (recipient : PlayerId := payer) :
      ContinuousEffect := { id, source, controller, target := .player recipient, op, timestamp := ⟨id⟩ }
  let bonus := if doubleDown then replacement 10 payer (.wagerTokenBonus 1)
    else replacement 10 payer (.addTokenCreation token 1) opponent
  let prepared := { s with activeEffects := [bonus, replacement 11 opponent .reduceTokensFromActionEffects] }
  let offered ← execute prepared source (.prim (.awardWager source opponent payer (.tokens [token, vigor.id])))
  let resolved ← runActions offered [act (.pickMode (if rippleFirst then 1 else 0))]
  return controlledPermanentCount resolved payer token == 0 &&
    controlledPermanentCount resolved opponent token == (if rippleFirst then 0 else 1) &&
    controlledPermanentCount resolved opponent vigor.id == (if rippleFirst || !doubleDown then 0 else 1)

private def rippleFrostbiteReplacement (rippleFirst boost : Bool) : Option Bool := do
  let frostbite := ELE.ELE_111
  let scales := PEN.PEN_253
  let (s, source) ← placeCard (board [scales, frostbite]) payer .permanent attackCard
  let (s, gear) ← placeCard s opponent .chest scales
  let reduction : ContinuousEffect := {
    id := 10, source, controller := payer, target := .player payer,
    op := .reduceTokensFromActionEffects, timestamp := ⟨10⟩ }
  let added : ContinuousEffect := {
    id := 11, source, controller := opponent, target := .player opponent
    op := .addTokenCreation frostbite.id 1, timestamp := ⟨11⟩ }
  let effects := reduction :: (if boost then [added] else [])
  let offer ← execute { s with activeEffects := effects } source
    (.prim (.createToken (.seated opponent) frostbite.id 1))
  let ordered ← runActions offer [act (.pickMode (if rippleFirst == boost then 1 else 0))]
  let resolved ← if rippleFirst then some ordered else
    runActions ordered [⟨.player opponent, .pickMode 1⟩]
  let declined ← if rippleFirst then some ordered else
    runActions ordered [⟨.player opponent, .pickMode 0⟩]
  return controlledPermanentCount resolved opponent frostbite.id == 0 &&
    (resolved.locate gear).isSome == rippleFirst && (declined.locate gear).isSome &&
    controlledPermanentCount declined opponent frostbite.id == (if !rippleFirst && boost then 1 else 0)

private def rippleExposed : Option Bool := do
  let card := HVY.HVY_209_B
  let frostbite := ELE.ELE_111
  let (s, held) ← placeInHand (board [card, frostbite]) payer card
  let (s, source) ← placeCard s payer .permanent attackCard
  let ready ← runActions s (act (.activateAbility held 0) :: passBoth)
  let instruction := Effect.prim (.equipmentOperation (.createFrostbiteAt (.eachOf (.seated opponent))))
  let choosing ← execute ready source instruction
  let settled ← runActions choosing [act (.pickMode 0)]
  return (settled.zone (.player opponent .head)).isEmpty &&
    [ZoneKind.chest, .arms, .legs].all (fun slot =>
      (settled.zone (.player opponent slot)).any (fun id => (settled.cardDefOf? id).any (·.id == frostbite.id)))

private def rippleExposedCompetition (reduceFirst : Bool) : Option Bool := do
  let scales := PEN.PEN_253
  let frostbite := ELE.ELE_111
  let (s, source) ← placeCard (board [scales, frostbite]) payer .permanent attackCard
  let (s, gear) ← placeCard s opponent .chest scales
  let reduction : ContinuousEffect := {
    id := 10, source, controller := payer, target := .player payer
    op := .reduceTokensFromActionEffects, timestamp := ⟨10⟩ }
  let increase := { reduction with
    id := 11, controller := opponent, target := .player opponent, timestamp := ⟨11⟩
    op := .addTokenCreation frostbite.id 1 }
  let instruction := Effect.prim (.equipmentOperation (.createFrostbiteAt .chooseAny (some (opponent, .legs))))
  let offered ← execute { s with activeEffects := [reduction, increase] } source instruction
  let start ← runActions offered [act (.pickMode (if reduceFirst then 1 else 0))]
  let declined ← if reduceFirst then some start else
    runActions start [⟨.player opponent, .pickMode 0⟩]
  let replaced ← if reduceFirst then some start else
    runActions start [⟨.player opponent, .pickMode 1⟩]
  let tokens (state : GameState) := state.zone (.player opponent .legs)
  return (tokens declined).length == (if reduceFirst then 0 else 1) &&
    (tokens replaced).isEmpty && (declined.locate gear).isSome &&
    (replaced.locate gear).isSome == reduceFirst

private def extraExposedFrostbite : Option Bool := do
  let frostbite := ELE.ELE_111
  let (s, source) ← placeCard (board [frostbite]) payer .permanent attackCard
  let extra : ContinuousEffect := {
    id := 10, source, controller := payer, target := .player opponent,
    op := .addTokenCreation frostbite.id 1, timestamp := ⟨10⟩ }
  let instruction := Effect.prim (.equipmentOperation (.createFrostbiteAt (.eachOf (.seated opponent))))
  let choosing ← execute { s with activeEffects := [extra] } source instruction
  let settled ← runActions choosing [act (.pickMode 1)]
  return ([ZoneKind.head, .chest, .arms, .legs].map (fun slot => (settled.zone (.player opponent slot)).length)) ==
    [1, 2, 1, 1]

#guard [false, true].all fun first => rippleExposedCompetition first == some true
#guard extraExposedFrostbite == some true

private def rippleWagerMixedKinds : Option Bool := do
  let gold := DYN.DYN_243.id
  let might := TCC.TCC_105.id
  let (s, source) ← placeCard (board [TCC.TCC_105]) payer .permanent attackCard
  let replacement (id : Nat) (op : EffectOp) : ContinuousEffect := {
    id, source, controller := payer, target := .player payer, op, timestamp := ⟨id⟩ }
  let ready := { s with activeEffects := [
    replacement 30 (.wagerTokenBonus 1), replacement 31 (.addTokenCreation might 1),
    replacement 32 .reduceTokensFromActionEffects ] }
  let offering ← execute ready source (.prim (.awardWager source payer opponent (.tokens [gold, might])))
  let outcomes := (legalActions offering).filterMap fun action => do
    let done ← runActions offering [action]
    return (controlledPermanentCount done payer gold, controlledPermanentCount done payer might)
  return outcomes.eraseDups.length == 3 && [(1, 2), (0, 2), (0, 0)].all outcomes.contains

#guard rippleWagerMixedKinds == some true

#guard [false, true].all fun wear => powerReplacement wear == some true
#guard [false, true].all fun first =>
  [0, 1, 2].all fun kind => competingPower first kind == some true
#guard [false, true].all fun legacy => doublingContinuous legacy == some true
#guard [false, true].all fun conditional => doublingLiveAttack conditional == some true
#guard gauntletsContinuous == some true
#guard gauntletsBeforeThreshold == some true
#guard gauntletsWeapon == some true
#guard ripple == some true
#guard rippleExposed == some true
#guard [false, true].all fun isAction => rippleShield isAction == some true
#guard [false, true].all fun first => rippleShield true (some first) == some true
#guard [false, true].all fun first =>
  [false, true].all fun boost => rippleFrostbiteReplacement first boost == some true
#guard [false, true].all fun first => rippleOrdinary first == some true && rippleCopy first == some true &&
    [false, true].all (fun doubleDown => rippleWager first doubleDown == some true)

#guard ante 1 [0, 3] 1 == some true
#guard ante 1 [3, 0] 0 == some true
#guard ante 5 [0, 1, 2, 3] 3 == some true
#guard [false, true].all fun discard => cheat discard == some true
#guard talk == some true

end FabTest.PenAndHvyWagers

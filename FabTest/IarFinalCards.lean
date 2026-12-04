module

import FabCards.IAR
import FabTest.CruSimulationFixtures
meta import FabCards.IAR
meta import FabTest.CruSimulationFixtures

namespace FabTest.IarFinalCards

open Fab FabCards FabTest.CruSimulationFixtures

#guard [IAR.IAR_159, IAR.IAR_221, IAR.IAR_179_B, IAR.IAR_180_R, IAR.IAR_228_R, IAR.IAR_244_R,
  IAR.IAR_256_Y, IAR.IAR_257_Y, IAR.IAR_259_Y, IAR.IAR_262_B].all fun card =>
  card.status == .full && card.wfBool

private def act (kind : ActionKind) : Action := ⟨.player payer, kind⟩
private def defend (kind : ActionKind) : Action := ⟨.player opponent, kind⟩

private def board (cards : List CardDef) (resources : Nat := 10) : GameState :=
  let s : GameState := {
    config := .ccDuel, cards := ⟨cards⟩, turn := 7, active := some payer, phase := .actionPhase,
    turnOrder := [payer, opponent], pending := [.priority payer 0] }
  ((s.setLife payer 33).setLife opponent 33).setPool payer { actionPoints := 2, resources }

private def strike : CardDef :=
  { id := ⟨"IAR final strike"⟩
    front := {
      name := "Test Strike", types := [.action], subtypes := [.attack], power := some 5,
      cost := some { actionPoints := 1, resources := 3 }, defense := some 3 } }

private def debt : CardDef := { strike with
  id := ⟨"IAR final debt"⟩
  front := { strike.front with name := "Test Debt", keywords := [.bloodDebt] } }

private def utility : CardDef :=
  { id := ⟨"IAR final utility"⟩
    front := {
      name := "Test Utility", types := [.action], defense := some 4
      keywords := [.goAgain], cost := some { actionPoints := 1 } } }

private def aura : CardDef :=
  { id := ⟨"IAR final aura"⟩
    front := { name := "Test Aura", types := [.action], subtypes := [.aura] } }

private def ally : CardDef :=
  { id := ⟨"IAR final ally"⟩
    front := { name := "Test Ally", types := [.action], subtypes := [.ally], power := some 2, life := some 5 } }

private def announceAtHero (s : GameState) (id : ObjId) : Option GameState := do
  let announced ← runActions s [act (.playCard id)]
  let target := act (.pickHeroTarget opponent)
  if (legalActions announced).contains target then runActions announced [target] else some announced

private def strikeAtHero (s : GameState) (id : ObjId) : Option GameState := do
  let announced ← announceAtHero s id
  runActions announced (passBoth ++ passBoth)

private def hit (s : GameState) : Option GameState :=
  runActions s (defend .defendDone :: passBoth ++ passBoth)

private def execute (s : GameState) (controller : PlayerId) (source : ObjId)
    (effects : List Effect) : Option (GameState × List Event) :=
  (advance 64 { s with pending := [
    .run controller source false [] effects, .flushTriggers, .priority payer 0] } []).toOption

private def deal (kind : DamageKind) (target : PlayerId) (amount : Nat) : Effect :=
  .prim (.dealDamage kind (.seated target) (.const (Int.ofNat amount)))

private def zoneCards (s : GameState) (p : PlayerId) (zone : ZoneKind) : List CardId :=
  (s.zone (.player p zone)).filterMap fun id => (s.cardDefOf? id).map (·.id)

private def baalghor : Option Bool := do
  let card := IAR.IAR_159
  let pitch := { utility with front := { utility.front with pitch := some 3, color := some .blue } }
  let (s, hero) ← placeCard (board [card, strike, pitch] 0) payer .hero card
  let (s, pay) ← placeInHand s payer pitch
  let (s, attack) ← placeInHand s payer strike
  let announcing ← announceAtHero s attack
  let paid ← runActions announcing [act (.pitchCard pay)]
  let banished ← resolveSingleTrigger paid
  let (fresh, _) ← placeCard (board [card, strike]) payer .hero card
  let (fresh, reserved) ← placeCard fresh payer .banished strike
  let (permitted, _) ← execute fresh payer hero [.prim (.permitBanishedAction (.declared reserved))]
  let played ← strikeAtHero permitted reserved
  let link ← played.combat.bind CombatChain.activeLink?
  return zoneCards banished payer .banished == [pitch.id] &&
    (banished.zone (.player payer .pitch)).isEmpty && linkAttackPower played link == 8

#guard baalghor == some true

private def baalghorPower (heroPlayer : PlayerId) : Option Nat := do
  let card := IAR.IAR_159
  let (s, hero) ← placeCard (board [card, strike]) heroPlayer .hero card
  let (s, reserved) ← placeCard s opponent .banished strike
  let (allowed, _) ← execute s payer hero [.prim (.permitBanishedAction (.declared reserved))]
  let played ← strikeAtHero allowed reserved
  let link ← played.combat.bind CombatChain.activeLink?
  return linkAttackPower played link

#guard baalghorPower payer == some 5
#guard baalghorPower opponent == some 8

private def blasmophet (chooseDebt : Bool) : Option Bool := do
  let card := IAR.IAR_221
  let s := createTokens (board [card, debt, utility]) payer card.id 1
  let [demon] := s.zone (.player payer .permanent) | none
  let (s, first) ← placeCard s payer .banished debt
  let (s, second) ← placeCard s payer .banished debt
  let (s, food) ← placeInHand s payer (if chooseDebt then debt else utility)
  let spent ← strikeAtHero s first
  let endPhase := beginEndPhase s payer []
  let (queued, _) ← (advance 64 { endPhase with pending := [.flushTriggers, .resolveStack] } []).toOption
  let [trigger] := queued.pendingTriggers | none
  let choosing ← runActions queued [act (.pickTriggerStart payer), act (.pickTrigger trigger.id)]
  let fed ← runActions choosing [act (.pickShuffleCard (some food)), act (.pickShuffleCard none)]
  return canPlayFromBanished s payer first && !canPlayFromBanished spent payer second &&
    spent.usedBanishedPlaySources.contains demon && (fed.locate demon).isSome == chooseDebt

#guard blasmophet true == some true
#guard blasmophet false == some true

private def ferryman (mode : Nat) : Option Bool := do
  let spell := IAR.IAR_179_B
  let (s, card) ← placeInHand (board [spell, debt, strike]) payer spell
  let (s, _) ← placeCard s payer .deck strike
  let (s, _) ← placeCard s payer .banished debt
  let (s, _) ← placeCard s opponent .banished debt
  let choosing ← runActions s (act (.playCard card) :: passBoth)
  let settled ← runActions choosing [act (.pickMode mode)]
  return (settled.poolOf payer).actionPoints == 2 && zoneCards settled payer .banished == [] &&
    zoneCards settled opponent .banished == [debt.id] &&
    zoneCards settled payer .deck == [strike.id] ++ (if mode == 0 then [spell.id, debt.id] else [debt.id, spell.id])

#guard ferryman 0 == some true
#guard ferryman 1 == some true

private def borrowedFerryman : Option Bool := do
  let spell := IAR.IAR_179_B
  let (s, source) ← placeCard (board [spell, debt]) opponent .banished spell
  let (s, _) ← placeCard s payer .banished debt
  let (allowed, _) ← execute s payer ⟨999⟩ [.prim (.permitBanishedAction (.declared source))]
  let settled ← runActions allowed (act (.playCard source) :: passBoth)
  return zoneCards settled payer .deck == [debt.id] &&
    zoneCards settled opponent .graveyard == [spell.id] && (settled.poolOf payer).actionPoints == 2

#guard borrowedFerryman == some true

private def planar (takeForeign : Bool) : Option Bool := do
  let spell := IAR.IAR_180_R
  let reaper := IAR.IAR_176_Y
  let gate := IAR.IAR_222
  let s := createTokens (board [spell, reaper, gate]) payer gate.id 1
  let (s, card) ← placeInHand s payer spell
  let (s, foreign) ← placeCard s opponent .banished reaper
  let (s, ours) ← placeCard s payer .banished reaper
  let spellResolved ← runActions s (act (.playCard card) :: passBoth)
  let [first, other] := spellResolved.zone (.player payer .permanent) | none
  let activate (source target : ObjId) := act (.activateAbility source 0 (some target))
  let selected := if takeForeign then foreign else ours
  let used ← runActions spellResolved (activate first selected :: passBoth)
  let played ← strikeAtHero used selected
  let link ← played.combat.bind CombatChain.activeLink?
  return !(legalActions s).any (fun a => a == activate first foreign || a == activate other foreign) &&
    (legalActions spellResolved).contains (activate first foreign) &&
    !(legalActions used).contains (activate other foreign) &&
    (legalActions used).contains (activate other ours) && canPlayFromBanished used payer selected &&
    link.playedFromBanished && linkHasKeyword played link .goAgain == !takeForeign &&
    linkAttackPower played link == reaper.front.power.getD 0 + if takeForeign then 0 else 1

#guard planar true == some true
#guard planar false == some true

private def ownBanishedConditions (owner : PlayerId) : Option Bool := do
  let unbound := IAR.IAR_178_R
  let enshrine := IAR.IAR_139_Y
  let gate := IAR.IAR_222
  let (s, attacker) ← placeCard (board [unbound, enshrine, gate]) owner .banished unbound
  let (s, spell) ← placeCard s owner .banished enshrine
  let (granted, _) ← execute s payer ⟨999⟩ [
    .prim (.permitBanishedAction (.declared attacker)), .prim (.permitBanishedAction (.declared spell))]
  let announced ← announceAtHero granted attacker
  let attacking ← runActions announced passBoth
  let settled ← resolveSingleTrigger attacking
  let paid ← runActions granted [act (.playCard spell)]
  return controlledPermanentCount settled payer gate.id == (if owner == payer then 1 else 0) &&
    (paid.poolOf payer).resources == (if owner == payer then 8 else 10)

#guard ownBanishedConditions payer == some true
#guard ownBanishedConditions opponent == some true

private def violentGusto (decline : Bool) : Option Bool := do
  let spell := IAR.IAR_228_R
  let different := { aura with
    id := ⟨"IAR final different aura"⟩
    front := { aura.front with name := "Different Aura" } }
  let (s, card) ← placeInHand (board [spell, aura, different]) payer spell
  let (s, _) ← placeCard s opponent .permanent different
  let (s, _) ← placeCard s opponent .permanent aura
  let (s, _) ← placeCard s opponent .permanent aura
  let (s, _) ← placeCard s payer .permanent aura
  let announced ← announceAtHero s card
  let attacked ← runActions announced passBoth
  let choosing ← resolveSingleTrigger attacked
  let named ← runActions choosing [act (.pickMode (if decline then 0 else 1))]
  let defenderReady ← runActions named passBoth
  let crossed ← hit defenderReady
  let settled ← resolveSingleTrigger crossed
  let returned := if decline then [] else [aura.id, aura.id]
  return zoneCards named opponent .hand == returned.take 1 &&
    zoneCards settled opponent .hand == returned && zoneCards settled payer .permanent == [aura.id] &&
    (zoneCards settled opponent .permanent).contains different.id

#guard violentGusto true == some true
#guard violentGusto false == some true

private def crushingHeadache (denied : Bool) : Option Bool := do
  let spell := IAR.IAR_244_R
  let denial := { aura with front := { aura.front with abilities := [
    .static_ none .self_ .forbidEffectDrawRevealSearch] } }
  let (s, card) ← placeInHand (board [spell, denial, strike, utility]) payer spell
  let (s, _) ← placeInHand s opponent utility
  let (s, _) ← placeInHand s opponent strike
  let (s, hidden) ← placeCard s opponent .arsenal utility
  let s := updateSingleObject s hidden (fun o => { o with faceDown := !denied })
  let s ← if denied then (placeCard s payer .permanent denial).map Prod.fst else some s
  let attacked ← strikeAtHero s card
  let crushed ← hit attacked
  let settled ← resolveSingleTrigger crushed
  return settled.lifeOf opponent == 23 &&
    (zoneCards settled opponent .hand).contains utility.id == denied &&
    (zoneCards settled opponent .arsenal).contains utility.id == denied &&
    (zoneCards settled opponent .hand).contains strike.id &&
    (zoneCards settled opponent .graveyard).count utility.id == if denied then 0 else 2

#guard crushingHeadache false == some true
#guard crushingHeadache true == some true

private def chorus (emptyHand : Bool) : Option Bool := do
  let spell := IAR.IAR_256_Y
  let guardian := { strike with front := { strike.front with supertypes := [.class_ .guardian] } }
  let (s, auraCard) ← placeInHand (board [spell, guardian, utility]) payer spell
  let (s, attack) ← placeInHand s payer guardian
  let (s, _) ← placeCard s payer .deck utility
  let installed ← runActions s (act (.playCard auraCard) :: passBoth)
  let s ← if emptyHand then some installed else (placeInHand installed payer utility).map Prod.fst
  let attacking ← strikeAtHero s attack
  let hitHero ← hit attacking
  let settled ← resolveSingleTrigger hitHero
  return (zoneCards settled payer .hand).count utility.id == 1 &&
    (zoneCards settled payer .deck).isEmpty == emptyHand

#guard chorus true == some true
#guard chorus false == some true

private def chorusAfterAttack : Option Bool := do
  let spell := IAR.IAR_256_Y
  let revered := { strike with front := { strike.front with supertypes := [.talent .revered] } }
  let (s, auraCard) ← placeInHand (board [spell, revered, utility]) payer spell
  let (s, attack) ← placeInHand s payer revered
  let (s, _) ← placeCard s payer .deck utility
  let attacking ← strikeAtHero s attack
  let reacting ← runActions attacking (defend .defendDone :: passBoth)
  let installed ← runActions reacting (act (.playCard auraCard) :: passBoth)
  let hitHero ← runActions installed passBoth
  let settled ← resolveSingleTrigger hitHero
  return (zoneCards settled payer .hand) == [utility.id]

#guard chorusAfterAttack == some true

private def stormgarden (foreign : Bool) : Option Bool := do
  let card := IAR.IAR_257_Y
  let flow := OMN.OMN_203
  let (s, spell) ← placeInHand (board [card, flow]) payer card
  let withAura ← runActions s (act (.playCard spell) :: passBoth)
  let entered ← resolveSingleTrigger withAura
  let (ready, owner) := if foreign then (createTokens entered opponent flow.id 1, opponent)
    else (entered, payer)
  let [token] := (ready.zone (.player owner .permanent)).filter (fun id =>
    (ready.obj? id).any (·.kind == .token flow.id)) | none
  let (prepared, _) ← execute ready payer spell [.prim (.destroy (.declared token))]
  let amplified ← resolveSingleTrigger prepared
  let (damaged, _) ← execute amplified payer spell [deal .arcane opponent 1]
  let later := createTokens damaged payer flow.id 1
  let next ← (later.zone (.player payer .permanent)).find? fun id =>
    (later.obj? id).any (·.kind == .token flow.id)
  let (destroyedAgain, _) ← execute later payer spell [.prim (.destroy (.declared next))]
  return damaged.lifeOf opponent == 31 && destroyedAgain.pendingTriggers.isEmpty &&
    destroyedAgain.destroyedCardsByPlayerThisTurn.length == 2

#guard stormgarden false == some true
#guard stormgarden true == some true

private def consecration (shadow : Bool) (living : Bool) : Option Bool := do
  let spell := IAR.IAR_259_Y
  let activeAlly := { ally with
    id := ⟨"IAR final active ally"⟩
    front := { ally.front with
      name := "Test Active Ally"
      supertypes := if shadow then [.talent .shadow] else [.generic] } }
  let (s, card) ← placeInHand (board [spell, ally, activeAlly]) payer spell
  let (s, source) ← placeCard s opponent .permanent activeAlly
  let (s, target) ← placeCard s payer .permanent ally
  let chosen ← runActions s (act (.playCard card) :: act (.pickObjectTarget source) :: passBoth)
  let damage := if living then
    Effect.prim (.dealDamageToLiving .generic (.declared target) (.const 2))
    else deal .physical payer 2
  let (settled, events) ← execute chosen opponent source [damage]
  let (more, _) ← execute settled opponent (if shadow then target else source) [deal .arcane payer 1]
  let (cleaned, _) ← microStep { more with pending := [.endTurnCleanup payer] }
  return (settled.lifeOf payer == 33) && (settled.characteristics target).any (·.life == some 5) &&
    (more.lifeOf payer == if shadow then 32 else 33) &&
    settled.faceUpBanishedContents opponent == [] &&
    ((settled.zone (.player opponent .banished)).length == if shadow then 1 else 0) &&
    events.contains (.allyDiedInBanishment source) == shadow && cleaned.activeReplacements.isEmpty

#guard [false, true].all fun shadow => [false, true].all fun living =>
  consecration shadow living == some true

private def consecrationOrder (chainFirst : Bool) (simultaneous : Bool) : Option Bool := do
  let spell := IAR.IAR_259_Y
  let endurance := CounterKind.named "endurance"
  let guarded := { ally with
    front := { ally.front with
      abilities := [.static_ none .self_ (.preventOwnDamageWithCounter endurance 3)] } }
  let shadow := { ally with
    id := ⟨"IAR final source shadow ally"⟩
    front := { ally.front with name := "Test Shadow Ally", supertypes := [.talent .shadow] } }
  let (s, card) ← placeInHand (board [spell, shadow, guarded]) payer spell
  let (s, source) ← placeCard s opponent .permanent shadow
  let (s, target) ← placeCard s payer .permanent guarded
  let s := updateSingleObject s target (·.addCounterVal endurance 1)
  let installed ← runActions s (act (.playCard card) :: act (.pickObjectTarget source) :: passBoth)
  let instruction := if simultaneous then
      Prim.arcaneDamageToMany (.livingObjects 2 [target] none)
    else .dealDamageToLiving .physical (.declared target) (.const 2)
  let (choosing, _) ← execute installed opponent source [.prim instruction]
  let .chooseReplacement controller .prevention options false ::
      .arcaneDamage _ effects _ .readChoice _ :: _ := choosing.pending | none
  let effect ← effects.find? fun effect => match effect.action with
    | .preventAllFromAlly _ => chainFirst
    | .counterPrevent _ _ => !chainFirst
    | _ => false
  let choice : ActionKind := .pickReplacement (some effect.id)
  let (settled, events) ← (step 64 choosing (act choice)).toOption
  return controller == payer && options.length == 2 &&
    !(legalActions choosing).contains (defend choice) &&
    (settled.characteristics target).any (·.life == some 5) &&
    (settled.obj? target).any (fun object => object.counterCount endurance == if chainFirst then 1 else 0) &&
    (settled.locate source).isNone == chainFirst &&
    events.contains (.allyDiedInBanishment source) == chainFirst

#guard [false, true].all fun chainFirst => [false, true].all fun simultaneous =>
  consecrationOrder chainFirst simultaneous == some true

private def consecrationAttack : Option Bool := do
  let spell := IAR.IAR_259_Y
  let attack := Ability.activated .action false { actionPoints := 1 } [] none true
    { body := .prim .allyAttack }
  let shadow := { ally with front := { ally.front with
    supertypes := [.talent .shadow], abilities := [attack] } }
  let (s, source) ← placeCard (board [spell, shadow]) payer .permanent shadow
  let (s, chains) ← placeInHand s opponent spell
  let fighting ← runActions s (act (.activateAbility source 0) :: passBoth ++ passBoth)
  let reacting ← runActions fighting (defend .defendDone :: passBoth ++ [act .pass])
  let shielded ← runActions reacting ([defend (.playCard chains), defend (.pickObjectTarget source)] ++
    passBoth.reverse)
  let done ← runActions shielded (passBoth ++ passBoth)
  let link ← done.combat.bind CombatChain.activeLink?
  return done.lifeOf opponent == 33 && (done.locate source).isNone &&
    (done.zone (.player payer .banished)).length == 1 &&
    link.damageDealt == 0 && link.goAgainGranted && (done.poolOf payer).actionPoints == 2

#guard consecrationAttack == some true

private def consecrationVersusEndurance (chainFirst : Bool) : Option Bool := do
  let spell := IAR.IAR_259_Y
  let endurance := CounterKind.named "endurance"
  let dragon := UPR.UPR_017_R
  let attack := Ability.activated .action false { actionPoints := 1 } [] none true
    { body := .prim .allyAttack }
  let shadow := { ally with front := { ally.front with
    supertypes := [.talent .shadow], abilities := [attack] } }
  let (s, source) ← placeCard (board [spell, dragon, shadow]) payer .permanent shadow
  let (s, target) ← placeCard s opponent .permanent dragon
  let (s, chains) ← placeInHand s opponent spell
  let s := updateSingleObject s target (fun object =>
    { object.addCounterVal endurance 1 with faceState := .back })
  let (heroShielded, _) ← execute s opponent target [
    .prim (.preventNextDamage .controller (.const 3) .thisTurn (some .physical))]
  let ready ← runActions heroShielded ([act .pass, defend (.playCard chains), defend (.pickObjectTarget source)] ++
    passBoth.reverse)
  let offered ← runActions ready ([act (.activateAbility source 0), act (.pickObjectTarget target)] ++
    passBoth ++ passBoth ++ passBoth)
  let .chooseReplacement chooser .prevention options false ::
      .arcaneDamage _ effects damage .readChoice (some _) :: _ := offered.pending | none
  let selected ← effects.find? fun effect => match effect.action with
    | .preventAllFromAlly _ => chainFirst
    | .counterPrevent _ _ => !chainFirst
    | _ => false
  let defended ← runActions offered [defend (.pickReplacement (some selected.id))]
  let settled ← runActions defended passBoth
  let link ← settled.combat.bind CombatChain.activeLink?
  return chooser == opponent && damage.livingTarget == some target && options.length == 2 &&
    (settled.obj? target).any (fun o => o.counterCount endurance == if chainFirst then 1 else 0) &&
    (settled.locate source).isNone == chainFirst && link.damageDealt == 0 &&
    link.goAgainGranted && (settled.poolOf payer).actionPoints == 2 &&
    settled.activeReplacements.any (fun effect => effect.action == .shieldPrevent 3 (some .physical))

#guard consecrationVersusEndurance false == some true
#guard consecrationVersusEndurance true == some true

private def hoodwink (discardMore : Bool) : Option Bool := do
  let card := IAR.IAR_262_B
  let (s, hand) ← placeInHand (board [card, utility]) payer card
  let (s, other) ← placeInHand s payer utility
  let choosing ← runActions s [act (.activateAbility hand 0 none)]
  let selected ← if discardMore then runActions choosing [act (.pickShuffleCard (some other))] else some choosing
  let shielded ← runActions selected (act (.pickShuffleCard none) :: passBoth)
  let (damaged, _) ← execute shielded opponent ⟨999⟩ [deal .physical payer 1, deal .arcane payer 4, deal .arcane payer 4]
  return !(legalActions choosing).contains (act (.pickShuffleCard (some hand))) &&
    (zoneCards shielded payer .graveyard).contains card.id &&
    (zoneCards shielded payer .graveyard).contains utility.id == discardMore &&
    (damaged.lifeOf payer == if discardMore then 31 else 27)

#guard hoodwink true == some true
#guard hoodwink false == some true

end FabTest.IarFinalCards

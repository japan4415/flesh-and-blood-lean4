module

import FabTest.EleFusionFixtures
meta import FabTest.EleFusionFixtures

/-! # Tales of Aria Runeblade setup for one attack action card -/

namespace FabTest.EleRunebladeNextAttackSimulations

open Fab FabTest.CruSimulationFixtures FabTest.EleFusionFixtures

private def board (cards : List CardDef) : GameState :=
  let initial : GameState :=
    { config := GameConfig.ccDuel, cards := ⟨cards⟩, turn := 3, active := some payer
      turnOrder := [payer, opponent], phase := .actionPhase, pending := [.priority payer 0] }
  ((initial.setLife payer 30).setLife opponent 30).setPool payer { actionPoints := 3 }

private def finish (state : GameState) : Option GameState := do
  runActions state (⟨.player opponent, .defendDone⟩ :: (passBoth ++ passBoth ++ passBoth ++ passBoth))

-- ELE085–ELE087 grant targeted arcane damage regardless of Fusion. A
-- weapon does not consume the grant, which applies only to the next card.
private def bramble (powerBonus : Int) (fused selfTarget shield : Bool) : Option Bool := do
  let target := if selfTarget then payer else opponent
  let arcane : Effect := .prim (.dealDamage .arcane (.seated target) (.const 1))
  let apply := Effect.grant (.nextAttack .attackAction) (.grantTrigger .onAttack none arcane) .thisTurn
  let power := Effect.grant (.nextCardPlayed .attackAction) (.addPower (.const powerBonus)) .thisTurn
  let spell : CardDef :=
    { id := ⟨"simulation-next-attack-action-arcane-setup"⟩
      front := { name := "Test next attack action setup", types := [.action], keywords := [.goAgain],
                 defense := some 2, cost := some { actionPoints := 1 },
                 playEffect := some { body := .seqL [apply, .ifThen .additionalCostPaid power .nop] } } }
  let weapon : CardDef :=
    { id := ⟨"simulation-then-weapon"⟩
      front := { name := "Test earlier weapon", types := [.weapon], subtypes := [.oneHanded], power := some 1,
                 abilities := [.activated .action true {} [] none false { body := .prim .weaponAttack }] } }
  let attack : CardDef :=
    { id := ⟨"simulation-next-attack-action-arcane-source"⟩
      front := { name := "Test receiving attack card", types := [.action], subtypes := [.attack], power := some 2,
                 cost := some { actionPoints := 1 } } }
  let forged : CardDef :=
    { id := ⟨"simulation-next-attack-action-earth-material"⟩
      front := { name := "Test Earth material", types := [.action], supertypes := [.talent .earth] } }
  let (armed, sword) ← placeCard (board [spell, weapon, attack, forged]) payer .weapon weapon
  let (holding, spellId) ← placeInHand armed payer spell
  let (supplying, proof) ← placeInHand holding payer forged
  let (withFirst, first) ← placeInHand supplying payer attack
  let (ready, later) ← placeInHand withFirst payer attack
  let (paid, _) ← playWithFusion ready payer spellId [.talent .earth] true (if fused then [proof] else [])
  let prepared ← runActions paid passBoth
  let usingWeapon ← runActions prepared (⟨.player payer, .attackWeapon sword⟩ :: (passBoth ++ passBoth))
  let bladeLink ← usingWeapon.combat.bind CombatChain.activeLink?
  let afterWeapon ← finish usingWeapon
  let shielded := if shield then (execPrim afterWeapon target proof []
    (.preventNextDamage .controller (.const 1) .thisTurn (some .arcane))).1 else afterWeapon
  let attacking ← runActions shielded (⟨.player payer, .playCard first⟩ :: passBoth)
  let link ← attacking.combat.bind CombatChain.activeLink?
  let live ← link.attack
  let [trigger] ← some attacking.pendingTriggers | none
  let resolved ← runActions attacking ([⟨.player payer, .pickTriggerStart payer⟩,
    ⟨.player payer, .pickTrigger trigger.id⟩] ++ passBoth)
  let defending ← runActions resolved passBoth
  let firstResult ← finish defending
  let nextAttack ← runActions firstResult (⟨.player payer, .playCard later⟩ :: (passBoth ++ passBoth))
  let nextLink ← nextAttack.combat.bind CombatChain.activeLink?
  let finished ← finish nextAttack
  let amount := if shield then 0 else 1
  return (prepared.poolOf payer).actionPoints == 3 && linkAttackPower usingWeapon bladeLink == 1 &&
    afterWeapon.arcaneDamageThisTurn.isEmpty && afterWeapon.activeEffects.length == (if fused then 2 else 1) &&
    linkAttackPower attacking link == (2 + (if fused then powerBonus else 0)).toNat &&
    resolved.arcaneDamageFrom live == amount && resolved.arcaneDamageDealtTo payer target == amount &&
    resolved.activeEffects.isEmpty && linkAttackPower nextAttack nextLink == 2 &&
    nextAttack.pendingTriggers.isEmpty && finished.lifeOf payer == 30 - (if selfTarget then amount else 0) &&
    finished.lifeOf opponent == 25 - (if selfTarget then 0 else amount) - (if fused then powerBonus else 0)

#guard [3, 2, 1].all fun bonus => [true, false].all fun fused =>
  [true, false].all fun target => [true, false].all fun shield =>
    bramble bonus fused target shield == some true

-- ELE079–ELE081 present two independent optional graveyard moves at
-- attack time. Each button resolves through its own trigger layer.
private def replenish (power : Int) (fused prior takeAttack takeAction : Bool) : Option Bool := do
  let command : CardDef :=
    { id := ⟨"simulation-graveyard-replenishing-attack"⟩
      front := { name := "Test replenishing attack", types := [.action], subtypes := [.attack],
                 power := some power, defense := some 3, cost := some { actionPoints := 1, resources := 2 } } }
  let assault : CardDef :=
    { id := ⟨"simulation-replenish-attack-candidate"⟩
      front := { name := "Test attack candidate", types := [.action], subtypes := [.attack] } }
  let utility : CardDef :=
    { id := ⟨"simulation-replenish-action-candidate"⟩
      front := { name := "Test non-attack candidate", types := [.action] } }
  let instant : CardDef :=
    { id := ⟨"simulation-replenish-ineligible-card"⟩
      front := { name := "Test card outside both action filters", types := [.instant] } }
  let earth : CardDef :=
    { id := ⟨"simulation-replenish-earth-proof"⟩
      front := { name := "Test Earth for replenishing attack", types := [.action], supertypes := [.talent .earth] } }
  let initial := (board [command, assault, utility, instant, earth]).setPool payer
    { resources := 2, actionPoints := 1 }
  let (holding, source) ← placeInHand initial payer command
  let (withEarth, proof) ← placeInHand holding payer earth
  let (withAttack, chooseAttack) ← placeCard withEarth payer .graveyard assault
  let (withAction, chooseUtility) ← placeCard withAttack payer .graveyard utility
  let (withInstant, keep) ← placeCard withAction payer .graveyard instant
  let (ready, top) ← placeCard withInstant payer .deck instant
  let arcane := Effect.prim (.dealDamage .arcane (.seated opponent) (.const 1))
  let staged := { ready with pending := .run payer proof false [] [arcane] :: ready.pending }
  let earlier ← if prior then ((advance 64 staged []).toOption).map Prod.fst else some ready
  let (paid, _) ← playWithFusion earlier payer source [.talent .earth] true (if fused then [proof] else [])
  let layer ← (paid.zone .stack).head?
  let info ← paid.layerMeta.get? layer.n
  let option (id : ObjId) : Effect := .may (.prim (.moveCard (.declared id) .deck .bottom false)) .nop
  let attackMove := option chooseAttack
  let actionMove := option chooseUtility
  let whenAttacking (body : Effect) : Ability := .triggered .onAttack false none none { body }
  let abilities :=
    (if info.additionalCostPaid then [whenAttacking attackMove] else []) ++
    (if paid.arcaneDamageDealtTo payer opponent > 0 then [whenAttacking actionMove] else [])
  let marked := { paid with layerMeta := paid.layerMeta.insert layer.n { info with attackAbilities := abilities } }
  let attacking ← runActions marked passBoth
  let pending := attacking.pendingTriggers
  let resolved ← if pending.isEmpty then some attacking else do
    let stack := ⟨.player payer, .pickTriggerStart payer⟩ :: pending.map
      (fun t => Action.mk (.player payer) (.pickTrigger t.id))
    let stacked ← runActions attacking stack
    pending.reverse.foldlM (fun state t =>
      runActions state (passBoth ++ [⟨.player payer, .pickMay (if t.effect == attackMove then takeAttack else takeAction)⟩]))
      stacked
  let defending ← runActions resolved passBoth
  let finished ← finish defending
  let deck := resolved.zone (.player payer .deck)
  let expected := (if prior && takeAction then [utility.id] else []) ++
    (if fused && takeAttack then [assault.id] else [])
  return info.additionalCostPaid == fused && (paid.poolOf payer).resources == 0 &&
    pending.length == (if fused then 1 else 0) + (if prior then 1 else 0) &&
    deck.head? == some top && ((deck.drop 1).filterMap resolved.cardDefOf?).map (·.id) == expected &&
    resolved.locate keep == some (.player payer .graveyard) &&
    (resolved.locate chooseAttack).isNone == (fused && takeAttack) &&
    (resolved.locate chooseUtility).isNone == (prior && takeAction) &&
    finished.lifeOf opponent == 30 - power - (if prior then 1 else 0)

#guard [6, 5, 4].all fun power => [true, false].all fun fused =>
  [true, false].all fun prior => [true, false].all fun takeAttack => [true, false].all fun takeAction =>
    replenish power fused prior takeAttack takeAction == some true

end FabTest.EleRunebladeNextAttackSimulations

module

import FabTest.CruSimulationFixtures
meta import FabTest.CruSimulationFixtures

/-! # Tales of Aria Embodiment tokens -/

namespace FabTest.EleEmbodimentSimulations

open Fab FabTest.CruSimulationFixtures

private def board (cards : List CardDef) (active : PlayerId) : GameState :=
  let initial : GameState :=
    { config := GameConfig.ccDuel, cards := ⟨cards⟩, turn := 3, active := some active
      turnOrder := [payer, opponent], phase := .actionPhase, pending := [.priority active 0] }
  ((initial.setLife payer 30).setLife opponent 30).setPool active { actionPoints := 2 }

private def strike (name : String) (power : Int) : CardDef :=
  { id := ⟨name⟩
    front := { name, types := [.action], subtypes := [.attack], power := some power, defense := some 2
               cost := some { actionPoints := 1 } } }

private def create (state : GameState) (definition : CardDef) (count : Nat) : GameState :=
  (execPrim state payer ⟨0⟩ [] (.createToken .controller definition.id count)).1

private def resolve (state : GameState) : Option GameState := do
  let pending := state.pendingTriggers
  let choose := pending.map fun trigger => Action.mk (.player payer) (.pickTrigger trigger.id)
  let order := ⟨.player payer, .pickTriggerStart payer⟩ :: choose
  runActions state (order ++ (pending.flatMap fun _ => passBoth))

-- ELE109 modifies only non-attack action cards while they defend. Each
-- token contributes a separate point and is destroyed at its owner's start.
private def earth (count : Nat) : Option Bool := do
  let filter : CardFilter := { types := [.action], excludeSubtypes := [.attack] }
  let aura : CardDef :=
    { id := ⟨"simulation-embodiment-defense-aura"⟩
      front := { name := "Test defensive action aura", types := [.token], subtypes := [.aura],
                 abilities := [.static_ none (.allMatching .controller filter) (.addDefenseWhileDefending 1),
                   .triggered .onStartOfActionPhase false none none { body := .prim (.destroy .self_) }] } }
  let utility : CardDef :=
    { id := ⟨"simulation-embodiment-defense-action"⟩
      front := { name := "Test non-attack action", types := [.action], defense := some 2 } }
  let hit := strike "Test attack against Earth" 8
  let established := create (board [aura, hit, utility] opponent) aura count
  let (holding, attacker) ← placeInHand established opponent hit
  let (withAction, action) ← placeInHand holding payer utility
  let (ready, attack) ← placeInHand withAction payer hit
  let rival := passBoth.reverse
  let incoming ← runActions ready (⟨.player opponent, .playCard attacker⟩ :: (rival ++ rival))
  let (defended, events) ← (step 64 incoming ⟨.player payer, .defendCard action⟩).toOption
  let arrived ← events.findSome? fun
    | .moved old dst _ .combatChain => if old == action then some dst else none
    | _ => none
  let fullyDefended ← runActions defended [⟨.player payer, .defendCard attack⟩]
  let link ← fullyDefended.combat.bind CombatChain.activeLink?
  let hurt ← runActions fullyDefended (⟨.player payer, .defendDone⟩ :: (rival ++ rival))
  let finished ← runActions hurt (rival ++ rival)
  let atStart := { finished with
    phase := .startPhase, turn := ready.turn + 1, active := some payer, pending := [.actionPhaseStart payer] }
  let (turn, _) ← (advance 64 atStart []).toOption
  let expired ← resolve turn
  return (ready.zone (.player payer .permanent)).length == count &&
    objEffectiveDefense ready action == some 2 &&
    objEffectiveDefense defended arrived == some (Int.ofNat (2 + count)) &&
    linkTotalDefense fullyDefended link == 4 + count && hurt.lifeOf payer == 26 + Int.ofNat count &&
    turn.pendingTriggers.length == count && (expired.zone (.player payer .permanent)).isEmpty

#guard [1, 2].all fun count => earth count == some true

-- ELE110 persists through non-attack actions and weapon attacks. Its
-- native play trigger grants Go Again to the paid attack card.
private def lightning : Option Bool := do
  let grant := Effect.grant (.obj .currentAttack) (.grantKeyword .goAgain) .thisChainLink
  let aura : CardDef :=
    { id := ⟨"simulation-embodiment-attacking-aura"⟩
      front := { name := "Test attack action aura", types := [.token], subtypes := [.aura],
                 abilities := [.triggered (.onPlayCard .attackAction) false none none
                   { body := .seqL [.prim (.destroy .self_), grant] }] } }
  let utility : CardDef :=
    { id := ⟨"simulation-embodiment-action-before-attack"⟩
      front := { name := "Test non-attack action", types := [.action], keywords := [.goAgain],
                 cost := some { actionPoints := 1 } } }
  let axe : CardDef :=
    { id := ⟨"simulation-embodiment-weapon"⟩
      front := { name := "Test weapon excluded by the trigger", types := [.weapon], subtypes := [.oneHanded],
                 power := some 1, abilities := [.activated .action true {} [] none false { body := .prim .weaponAttack }] } }
  let attack := strike "Test attack action consuming aura" 2
  let finish (state : GameState) := runActions state
    (⟨.player opponent, .defendDone⟩ :: (passBoth ++ passBoth ++ passBoth ++ passBoth))
  let (armed, weapon) ← placeCard (create (board [aura, utility, axe, attack] payer) aura 1) payer .weapon axe
  let (withUtility, nonAttack) ← placeInHand armed payer utility
  let (withAttack, id) ← placeInHand withUtility payer attack
  let (ready, next) ← placeInHand withAttack payer attack
  let early ← runActions ready (⟨.player payer, .playCard nonAttack⟩ :: passBoth)
  let swinging ← runActions early (⟨.player payer, .attackWeapon weapon⟩ :: (passBoth ++ passBoth))
  let before ← finish swinging
  let paid ← runActions before [⟨.player payer, .playCard id⟩]
  let layer ← (paid.zone .stack).head?
  let bound := paid.pendingTriggers.map fun t => { t with effect := t.effect.bindPlayedAttack layer }
  let armed := { paid with pendingTriggers := bound }
  let consumed ← resolve armed
  let going ← runActions consumed (passBoth ++ passBoth)
  let link ← going.combat.bind CombatChain.activeLink?
  let first ← finish going
  let following ← runActions first (⟨.player payer, .playCard next⟩ :: (passBoth ++ passBoth))
  let nextLink ← following.combat.bind CombatChain.activeLink?
  let finished ← finish following
  return (early.zone (.player payer .permanent)).length == 1 &&
    (before.zone (.player payer .permanent)).length == 1 && paid.pendingTriggers.length == 1 &&
    (consumed.zone (.player payer .permanent)).isEmpty &&
    linkHasKeyword going link .goAgain && !(linkHasKeyword following nextLink .goAgain) &&
    (first.poolOf payer).actionPoints == 1 && (finished.poolOf payer).actionPoints == 0 &&
    finished.lifeOf opponent == 25

#guard lightning == some true

end FabTest.EleEmbodimentSimulations

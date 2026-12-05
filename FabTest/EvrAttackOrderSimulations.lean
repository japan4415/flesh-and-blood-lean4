module

import FabCards.EVR
import FabTest.CruSimulationFixtures
meta import FabCards.EVR
meta import FabTest.CruSimulationFixtures

namespace FabTest.EvrAttackOrderSimulations

open Fab FabTest.CruSimulationFixtures

private def board (cards : List CardDef) : GameState :=
  let initial : GameState :=
    { config := .ccDuel, cards := ⟨cards⟩, turn := 3, active := some payer
      turnOrder := [payer, opponent], phase := .actionPhase, pending := [.priority payer 0] }
  (((initial.setLife payer 40).setLife opponent 40).setPool payer
    { resources := 6, actionPoints := 8 }).setPool opponent { resources := 2 }

private def strike (name : String) (resources : Nat) (tags : List Subtype := []) (xFactor : Nat := 0) : CardDef :=
  { id := ⟨name⟩
    front := { name, types := [.action], subtypes := .attack :: tags
               power := some 5, defense := some 3, xCostFactor := xFactor
               cost := some { resources, actionPoints := 1 } } }

private def weapon (name : String) (subtype : Subtype) : CardDef :=
  { id := ⟨name⟩
    front := { name, types := [.weapon], subtypes := [subtype, .oneHanded], power := some 3
               abilities := [.activated .action false { actionPoints := 1 } [] none false
                 { body := .prim .weaponAttack }] } }

private def enterAttack (s : GameState) (action : ActionKind) : Option GameState :=
  runActions s (⟨.player payer, action⟩ :: (passBoth ++ passBoth))

private def reactions (s : GameState) : Option GameState :=
  runActions s (⟨.player opponent, .defendDone⟩ :: passBoth)

private def settle (s : GameState) : Option GameState :=
  reactions s >>= (runActions · (passBoth ++ passBoth))

private def currentPower (s : GameState) : Option Nat :=
  (s.combat.bind CombatChain.activeLink?).map (linkAttackPower s)

private def sliceScenario (slice : CardDef) (secondBonus : Nat) (afterFirst : Bool) : Option Bool := do
  let club := weapon "Test Slice and Dice club" .club
  let sword := weapon "Test Slice and Dice sword" .sword
  let dagger := strike "Test Slice and Dice dagger attack card" 0 [.dagger]
  let (armed, clubId) ← placeCard (board [slice, club, sword, dagger]) payer .weapon club
  let (equipped, swordId) ← placeCard armed payer .weapon sword
  let (holding, spell) ← placeInHand equipped payer slice
  let (ready, daggerId) ← placeInHand holding payer dagger
  let cast (s : GameState) := runActions s (⟨.player payer, .playCard spell⟩ :: passBoth)
  let prepared ← if afterFirst then some ready else cast ready
  let unmatched ← enterAttack prepared (.attackWeapon clubId)
  let afterClub ← settle unmatched
  let first ← enterAttack afterClub (.attackWeapon swordId)
  let afterSword ← settle first
  let buffed ← if afterFirst then runActions afterSword passBoth >>= cast else some afterSword
  let second ← enterAttack buffed (.playCard daggerId)
  let afterDagger ← settle second
  let third ← enterAttack afterDagger (.attackWeapon swordId)
  return currentPower unmatched == some 3 && currentPower first == some (if afterFirst then 3 else 4) &&
    currentPower second == some (5 + secondBonus) && currentPower third == some 3

#guard [(FabCards.EVR.EVR_057_R, 3), (FabCards.EVR.EVR_058_Y, 2), (FabCards.EVR.EVR_059_B, 1)].all
  (fun (card, bonus) => [true, false].all fun prior => sliceScenario card bonus prior == some true)

private def swingScenario (swing : CardDef) (bonus : Nat) : Option Bool := do
  let sword := weapon "Test In the Swing weapon" .sword
  let ordinary := strike "Test In the Swing non-weapon attack" 0
  let (equipped, swordId) ← placeCard (board [swing, sword, ordinary]) payer .weapon sword
  let (held, reaction) ← placeInHand equipped payer swing
  let (ready, attack) ← placeInHand held payer ordinary
  let play : Action := ⟨.player payer, .playCard reaction⟩
  let first ← enterAttack ready (.playCard attack)
  let afterOrdinary ← settle first
  let oneWeapon ← enterAttack afterOrdinary (.attackWeapon swordId)
  let tooEarly ← reactions oneWeapon
  let afterFirst ← runActions tooEarly (passBoth ++ passBoth)
  let twoWeapons ← enterAttack afterFirst (.attackWeapon swordId)
  let available ← reactions twoWeapons
  let target ← (available.combat.bind CombatChain.activeLink?).bind (·.attack)
  let declared ← runActions available [play]
  let resolved ← runActions declared passBoth
  let link ← resolved.combat.bind CombatChain.activeLink?
  return !(legalActions tooEarly).contains play && (legalActions available).contains play &&
    link.attack == some target && link.powerBonus == bonus &&
    currentPower resolved == some (3 + bonus)

#guard [(FabCards.EVR.EVR_063_R, 3), (FabCards.EVR.EVR_064_Y, 2), (FabCards.EVR.EVR_065_B, 1)].all
  (fun (card, bonus) => swingScenario card bonus == some true)

private def waxScenario (wax : CardDef) (resources : Nat) (usesX : Bool) : Option Bool := do
  let attack := strike "Test Wax On attack action" (if usesX then 0 else resources) [] (if usesX then 1 else 0)
  let (armed, attackId) ← placeInHand (board [wax, attack]) payer attack
  let (ready, waxId) ← placeInHand armed opponent wax
  let began ← runActions ready [⟨.player payer, .playCard attackId⟩]
  let paid ← if usesX then runActions began [⟨.player payer, .pickVariableResources (some resources)⟩]
    else some began
  let defending ← runActions paid (passBoth ++ passBoth)
  let react ← reactions defending
  let blocked ← runActions react [⟨.player payer, .pass⟩, ⟨.player opponent, .playCard waxId⟩]
  let settled ← runActions blocked passBoth.reverse
  let link ← settled.combat.bind CombatChain.activeLink?
  let expected := (wax.front.defense.getD 0).toNat + (if resources == 0 then 2 else 0)
  return linkTotalDefense settled link == expected

#guard [FabCards.EVR.EVR_050_R, FabCards.EVR.EVR_051_Y, FabCards.EVR.EVR_052_B].all
  (fun card => [0, 1].all fun cost => [true, false].all fun usesX => waxScenario card cost usesX == some true)

private def rainScenario (arrowAttack castByOpponent : Bool) : Option Bool := do
  let rain := FabCards.EVR.EVR_090_Y
  let arrow := strike "Test Rain Razors arrow" 0 [.arrow]
  let normal := strike "Test Rain Razors non-arrow" 0
  let bow : CardDef :=
    { id := ⟨"simulation-rain-razors-bow"⟩
      front := { name := "Test bow", types := [.weapon], subtypes := [.bow] } }
  let caster := if castByOpponent then opponent else payer
  let (equipped, _) ← placeCard (board [rain, arrow, normal, bow]) payer .weapon bow
  let (holding, spell) ← placeInHand equipped caster rain
  let (stored, inArsenal) ← placeCard holding payer .arsenal arrow
  let (ready, inHand) ← placeInHand stored payer normal
  let attack := if arrowAttack then inArsenal else inHand
  let reacting ← enterAttack ready (.playCard attack) >>= reactions
  let play : Action := ⟨.player caster, .playCard spell⟩
  let turnOrder := if castByOpponent then passBoth.reverse else passBoth
  let choose := if castByOpponent then [⟨.player payer, .pass⟩, play] else [play]
  let resolved ← runActions reacting (choose ++ turnOrder)
  return currentPower reacting == some 5 && currentPower resolved == some (if arrowAttack then 7 else 5) &&
    currentPower resolved.finishTurnEffects == some 5 &&
    (if arrowAttack then true else objEffectivePower resolved inArsenal == some 5)

#guard [true, false].all (fun arrowAttack => [true, false].all fun other => rainScenario arrowAttack other == some true)

end FabTest.EvrAttackOrderSimulations

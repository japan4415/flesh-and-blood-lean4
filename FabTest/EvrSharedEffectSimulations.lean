module

import FabCards.EVR
import FabTest.CruSimulationFixtures
meta import FabCards.EVR
meta import FabTest.CruSimulationFixtures

namespace FabTest.EvrSharedEffectSimulations

open Fab FabTest.CruSimulationFixtures

private def board (cards : List CardDef) : GameState :=
  let start : GameState :=
    { config := .ccDuel, cards := ⟨cards⟩, turn := 3, active := some payer
      turnOrder := [payer, opponent], phase := .actionPhase, pending := [.priority payer 0] }
  ((start.setLife payer 45).setLife opponent 45).setPool payer { resources := 8, actionPoints := 4 }

private def makeCard (name : String) (kind : Subtype) (resources : Nat) : CardDef :=
  { id := ⟨name⟩
    front := { name, types := [.action], subtypes := [kind]
               cost := some { resources, actionPoints := 1 } } }

private def imposing (x : Nat) (take : Bool) : Option Bool := do
  let visage := FabCards.EVR.EVR_022_B
  let cheap := makeCard "Test zero-cost aura" .aura 0
  let medium := makeCard "Test one-cost aura" .aura 1
  let expensive := makeCard "Test two-cost aura" .aura 2
  let other := makeCard "Test non-aura" .item 0
  let (held, source) ← placeInHand (board [visage, cheap, medium, expensive, other]) payer visage
  let (s, first) ← placeCard held payer .deck cheap
  let (s, second) ← placeCard s payer .deck medium
  let (s, third) ← placeCard s payer .deck expensive
  let (ready, wrongType) ← placeCard s payer .deck other
  let announcing ← runActions ready [⟨.player payer, .playCard source⟩]
  let pay (amount : Nat) : Action := ⟨.player payer, .pickVariableResources (some amount)⟩
  let searching ← runActions announcing (pay x :: passBoth)
  let pick (id : Option ObjId) : Action := ⟨.player payer, .pickShuffleCard id⟩
  let selected := if x == 0 then first else second
  let choosing ← if take then runActions searching [pick (some selected)] else some searching
  let shuffled ← runActions choosing [pick none]
  let deck : Zone := .player payer .deck
  let finished ← runActions shuffled [⟨.chance, .shuffleOrder (shuffled.zone deck).reverse⟩]
  let installed := (finished.zone (.player payer .permanent)).filterMap finished.cardDefOf?
  return !(legalActions announcing).contains (pay 3) && (legalActions searching).contains (pick (some first)) &&
    (legalActions searching).contains (pick (some second)) == (x > 0) &&
    !(legalActions searching).contains (pick (some third)) && !(legalActions searching).contains (pick (some wrongType)) &&
    installed.map (·.id) == (if take then [if x == 0 then cheap.id else medium.id] else []) &&
    (finished.poolOf payer).resources == 8 - 3 * x && (finished.poolOf payer).actionPoints == 4

#guard [0, 1].all fun x => [true, false].all fun take => imposing x take == some true

private def attackWithBoost (s : GameState) (card : CardDef) (boost : Bool) : Option GameState := do
  let (holding, source) ← placeInHand s payer card
  let declared ← runActions holding [⟨.player payer, .playCard source⟩]
  runActions declared (⟨.player payer, .pickMay boost⟩ :: (passBoth ++ passBoth))

private def tBoneScenario (card : CardDef) (earlier : Nat) (current withArmor : Bool) : Option Bool := do
  let prior : CardDef :=
    { id := ⟨"simulation-t-bone-earlier-attacker"⟩
      front := { name := "Test earlier boosted attack", types := [.action], subtypes := [.attack]
                 keywords := [.boost], power := some 1, cost := some { actionPoints := 1 } } }
  let target : CardDef :=
    { id := ⟨"simulation-t-bone-boost-payment"⟩
      front := { name := "Test Mechanologist item", types := [.action], subtypes := [.item]
                 supertypes := [.class_ .mechanologist] } }
  let firstArmor : CardDef :=
    { id := ⟨"simulation-t-bone-first-armor"⟩
      front := { name := "Test head equipment", types := [.equipment], subtypes := [.head], defense := some 2 } }
  let secondArmor : CardDef :=
    { id := ⟨"simulation-t-bone-second-armor"⟩
      front := { name := "Test chest equipment", types := [.equipment], subtypes := [.chest], defense := some 2 } }
  let ready := board [card, prior, target, firstArmor, secondArmor]
  let prepared ← (List.range (earlier + 1)).foldlM (fun state _ => (placeCard state payer .deck target).map Prod.fst) ready
  let (equipped, armor) ← if withArmor then do
      let (one, id) ← placeCard prepared opponent .head firstArmor
      let (two, _) ← placeCard one opponent .chest secondArmor
      some (two, some id)
    else some (prepared, none)
  let chain ← (List.range earlier).foldlM (fun state _ => do
    let attack ← attackWithBoost state prior true
    runActions attack (⟨.player opponent, .defendDone⟩ :: (passBoth ++ passBoth ++ passBoth))) equipped
  let attacking ← attackWithBoost chain card current
  let link ← attacking.combat.bind CombatChain.activeLink?
  let required := earlier > 0 || current
  let done : Action := ⟨.player opponent, .defendDone⟩
  let defended ← match armor with
    | none => some attacking
    | some id => runActions attacking [⟨.player opponent, .defendCard id⟩]
  return outstandingEquipmentDefense attacking link opponent == (if required then 1 else 0) &&
    (legalActions attacking).contains done == !(required && withArmor) && (legalActions defended).contains done

#guard [FabCards.EVR.EVR_073_R, FabCards.EVR.EVR_074_Y, FabCards.EVR.EVR_075_B].all
  (fun card => [0, 2].all fun earlier => [true, false].all fun current =>
    [true, false].all fun armor => tBoneScenario card earlier current armor == some true)

private def firebreathing : Option Bool := do
  let fire := FabCards.EVR.EVR_157_R
  let funded := (board [fire]).setPool payer { actionPoints := 1, resources := 4 }
  let (ready, source) ← placeInHand funded payer fire
  let defending ← runActions ready (⟨.player payer, .playCard source⟩ :: (passBoth ++ passBoth))
  let reacting ← runActions defending (⟨.player opponent, .defendDone⟩ :: passBoth)
  let link ← reacting.combat.bind CombatChain.activeLink?
  let attacker ← link.attack
  let use : Action := ⟨.player payer, .activateAbility attacker 0⟩
  let first ← runActions reacting (use :: passBoth)
  let second ← runActions first (use :: passBoth)
  return !(legalActions ready).contains ⟨.player payer, .activateAbility source 0⟩ &&
    linkAttackPower reacting link == 3 && linkAttackPower first link == 4 && linkAttackPower second link == 5 &&
    (first.poolOf payer).resources == 1 && (second.poolOf payer).resources == 0 &&
    !(legalActions second).contains use && linkAttackPower (second.expireEffects .thisCombatChain) link == 3

#guard firebreathing == some true

private def seeing : Option Bool := do
  let potion := FabCards.EVR.EVR_184_B
  let hero := FabCards.WTR.WTR_001
  let item := makeCard "Test private card seen by Potion of Seeing" .item 0
  let (withPotion, source) ← placeInHand (board [potion, hero, item]) payer potion
  let (firstHero, _) ← placeCard withPotion payer .hero hero
  let (withHeroes, target) ← placeCard firstHero opponent .hero hero
  let (ready, privateCard) ← placeInHand withHeroes opponent item
  let installed ← runActions ready (⟨.player payer, .playCard source⟩ :: passBoth)
  let id ← (installed.zone (.player payer .permanent)).head?
  let use : Action := ⟨.player payer, .activateAbility id 0 (some target)⟩
  let (paid, _) ← (step 64 installed use).toOption
  let looking ← runActions paid passBoth
  let .chooseShuffleCards observer _ _ _ _ (some choice) :: _ := looking.pending | none
  let done : Action := ⟨.player payer, .pickShuffleCard none⟩
  let finished ← runActions looking [done]
  return (paid.locate id).isNone && observer == payer && choice.viewedCards == some [privateCard] &&
    !(legalActions looking).contains ⟨.player opponent, .pickShuffleCard none⟩ &&
    finished.zone (.player opponent .hand) == [privateCard]

#guard seeing == some true

end FabTest.EvrSharedEffectSimulations

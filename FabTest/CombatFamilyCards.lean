module

import FabCards.CRU
import FabCards.MON
import FabCards.SUP
import FabTest.CruSimulationFixtures
meta import FabCards.CRU
meta import FabCards.MON
meta import FabCards.SUP
meta import FabTest.CruSimulationFixtures

namespace FabTest.CombatFamilyCards

open Fab FabTest.CruSimulationFixtures

private def board (cards : List CardDef) (resources : Nat := 12) : GameState :=
  let s : GameState :=
    { config := .ccDuel, cards := ⟨cards⟩, turn := 4, phase := .actionPhase, active := some payer
      turnOrder := [payer, opponent], pending := [.priority payer 0] }
  ((s.setLife payer 30).setLife opponent 30).setPool payer { resources, actionPoints := 3 }

private def attacker : CardDef :=
  { id := ⟨"combat-families-attack"⟩
    front := { name := "Attack fixture", types := [.action], subtypes := [.attack],
               cost := some { actionPoints := 1 }, power := some 2, defense := some 1 } }

private def armor : CardDef :=
  { id := ⟨"combat-families-armor"⟩
    front := { name := "Armor fixture", types := [.equipment], subtypes := [.head], defense := some 1 } }

private def play (id : ObjId) : Action := ⟨.player payer, .playCard id⟩

private def defending (s : GameState) (id : ObjId) : Option GameState :=
  runActions s (play id :: (passBoth ++ passBoth))

private def hit (s : GameState) : Option GameState :=
  runActions s (⟨.player opponent, .defendDone⟩ :: (passBoth ++ passBoth))

private def resolveSingleTrigger (s : GameState) : Option GameState := do
  let [trigger] ← some s.pendingTriggers | none
  runActions s ([⟨.player payer, .pickTriggerStart payer⟩,
    ⟨.player trigger.controller, .pickTrigger trigger.id⟩] ++ passBoth)

private def randomCost (card : CardDef) : Option Bool := do
  let (ready, source) ← placeInHand (board [card, attacker, armor]) payer card
  let rolledBack ← runActions ready [play source]
  let (s, first) ← placeInHand ready payer attacker
  let (s, second) ← placeInHand s payer armor
  let waiting ← runActions s [play source]
  let (paid, events) ← (step 64 waiting ⟨.chance, .shuffleOrder [second, first]⟩).toOption
  let [discarded] ← some (paid.zone (.player payer .graveyard)) | none
  let defending ← runActions paid (passBoth ++ passBoth)
  let link ← defending.combat.bind CombatChain.activeLink?
  return rolledBack.locate source == some (.player payer .hand) &&
    rolledBack.poolOf payer == ready.poolOf payer && paid.locate first == some (.player payer .hand) &&
    (paid.cardDefOf? discarded).any (·.id == armor.id) && events.contains (.discarded payer discarded) &&
    linkHasKeyword defending link .goAgain

#guard [FabCards.CRU.CRU_019_R, FabCards.CRU.CRU_020_Y, FabCards.CRU.CRU_021_B].all
  fun card => randomCost card == some true

private def serenity (card : CardDef) (amount : Nat) : Option Bool := do
  let (ready, source) ← placeInHand (board [card]) payer card
  let prepared ← runActions ready (play source :: passBoth)
  let arcane := (applyDamageWithPrevention prepared payer .arcane 2).1
  let physical := (applyDamageWithPrevention arcane payer .physical 5).1
  let next := (applyDamageWithPrevention physical payer .physical 1).1
  return arcane.lifeOf payer == 28 && physical.lifeOf payer == 23 + Int.ofNat amount &&
    next.lifeOf payer == 22 + Int.ofNat amount && next.activeReplacements.isEmpty

#guard [(FabCards.CRU.CRU_041_R, 3), (FabCards.CRU.CRU_042_Y, 2), (FabCards.CRU.CRU_043_B, 1)].all
  fun (card, amount) => serenity card amount == some true

private def pathing (card : CardDef) (reloadIt : Bool) : Option Bool := do
  let bow := FabCards.ARC.ARC_040
  let (s, _) ← placeCard (board [card, bow, attacker]) payer .weapon bow
  let (s, arrow) ← placeCard s payer .arsenal card
  let (s, replacement) ← placeInHand s payer attacker
  let damaged ← defending s arrow >>= hit
  let choice ← resolveSingleTrigger damaged
  let decision := if reloadIt then ActionKind.arsenalPut replacement else .arsenalSkip
  let loaded ← runActions choice [⟨.player payer, decision⟩]
  let arsenal := loaded.zone (.player payer .arsenal)
  return if reloadIt then
    arsenal.length == 1 && arsenal.all (fun id => (loaded.obj? id).any (·.faceDown))
  else arsenal.isEmpty && loaded.locate replacement == some (.player payer .hand)

#guard [FabCards.CRU.CRU_129_R, FabCards.CRU.CRU_130_Y, FabCards.CRU.CRU_131_B].all fun card =>
  pathing card true == some true && pathing card false == some true

private def hitMove (card : CardDef) (bonus : Nat) (destination : ZoneKind) : Option Bool := do
  let (s, source) ← placeInHand (board [card, attacker, armor]) payer card
  let (s, first) ← placeInHand s payer attacker
  let (s, second) ← placeInHand s payer attacker
  let (s, top) ← placeCard s payer .deck armor
  let enabled ← runActions s (play source :: passBoth)
  let modified ← defending enabled first
  let link ← modified.combat.bind CombatChain.activeLink?
  let damaged ← hit modified >>= resolveSingleTrigger
  let moved := damaged.zone (.player payer destination)
  let [object] ← some (if destination == .deck then moved.drop 1 else moved) | none
  let settled ← runActions damaged passBoth
  let following ← defending settled second
  let later ← following.combat.bind CombatChain.activeLink?
  return (destination != .deck || moved.head? == some top) &&
    (damaged.cardDefOf? object).any (·.id == attacker.id) &&
    linkAttackPower modified link == 2 + bonus && linkAttackPower following later == 2 &&
    later.grantedAbilities.isEmpty

#guard [(FabCards.MON.MON_081_R, 3), (FabCards.MON.MON_082_Y, 2), (FabCards.MON.MON_083_B, 1)].all
  fun (card, bonus) => hitMove card bonus .soul == some true
#guard [(FabCards.MON.MON_299_R, 3), (FabCards.MON.MON_300_Y, 2), (FabCards.MON.MON_301_B, 1)].all
  fun (card, bonus) => hitMove card bonus .deck == some true

private def normalFromBanish (card : CardDef) : Option Bool := do
  let cost ← card.front.cost.map (·.resources)
  let (ready, source) ← placeCard (board [card] cost) payer .banished card
  let hidden := updateSingleObject ready source (fun object => { object with faceDown := true })
  let short := ready.setPool payer { actionPoints := 1 }
  let rolledBack ← runActions short [play source]
  let paid ← runActions ready [play source]
  let layer ← (paid.zone .stack).head?
  return (legalActions ready).contains (play source) && !(legalActions hidden).contains (play source) &&
    rolledBack.locate source == some (.player payer .banished) &&
    (paid.poolOf payer).resources == 0 && (paid.layerMeta.get? layer.n).any (!·.runeGated)

#guard [FabCards.MON.MON_203_R, FabCards.MON.MON_204_Y, FabCards.MON.MON_205_B,
  FabCards.MON.MON_209_R, FabCards.MON.MON_210_Y, FabCards.MON.MON_211_B].all
  fun card => normalFromBanish card == some true

private def proportionalPower (card : CardDef) (perCard : Bool) : Option Bool := do
  let (s, source) ← placeInHand (board [card, attacker, armor]) payer card
  let (s, first) ← placeInHand s opponent attacker
  let (s, second) ← placeInHand s opponent attacker
  let (s, shield) ← placeCard s opponent .head armor
  let bare ← defending s source
  let equipped ← runActions bare [⟨.player opponent, .defendCard shield⟩]
  let single ← runActions equipped [⟨.player opponent, .defendCard first⟩]
  let double ← runActions single [⟨.player opponent, .defendCard second⟩]
  let power (s : GameState) := (s.combat.bind CombatChain.activeLink?).map (linkAttackPower s)
  let base := (card.front.power.getD 0).toNat
  return power bare == some (base + if perCard then 0 else 1) && power bare == power equipped &&
    power single == some (base + 1) && power double == some (base + if perCard then 2 else 0)

#guard [FabCards.MON.MON_284_R, FabCards.MON.MON_285_Y, FabCards.MON.MON_286_B].all
  fun card => proportionalPower card false == some true
#guard [FabCards.MON.MON_287_R, FabCards.MON.MON_288_Y, FabCards.MON.MON_289_B].all
  fun card => proportionalPower card true == some true

private def askingForTrouble : Option Bool := do
  let card := FabCards.SUP.SUP_140_Y
  let vigor := FabCards.TCC.TCC_107
  let (s, attack) ← placeInHand (board [card, vigor, attacker]) payer attacker
  let (s, defense) ← placeInHand s opponent card
  let declared ← defending s attack
  let waiting ← runActions declared [⟨.player opponent, .defendCard defense⟩, ⟨.player opponent, .defendDone⟩]
  let resolved ← resolveSingleTrigger waiting
  return controlledPermanentCount resolved payer vigor.id == 1 &&
    controlledPermanentCount resolved opponent vigor.id == 0

#guard askingForTrouble == some true

end FabTest.CombatFamilyCards

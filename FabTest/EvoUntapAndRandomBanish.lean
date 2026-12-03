module

import FabCards.OMN
import FabCards.PEN
import FabTest.CruSimulationFixtures
meta import FabCards.OMN
meta import FabCards.PEN
meta import FabTest.CruSimulationFixtures

namespace FabTest.EvoUntapAndRandomBanish

open Fab FabCards FabTest.CruSimulationFixtures

private def third : PlayerId := ⟨2⟩

private def board (cards : List CardDef) (multiplayer : Bool := false) : GameState :=
  let order := if multiplayer then [payer, opponent, third] else [payer, opponent]
  let config := if multiplayer then { format := .upf, mode := .upf 3 } else GameConfig.ccDuel
  let s : GameState := {
    config, cards := ⟨cards⟩, active := some payer, turnOrder := order, turn := 6
    phase := .actionPhase, pending := [.priority payer 0] }
  (order.foldl (fun s p => s.setLife p 40) s).setPool payer { resources := 4, actionPoints := 3 }

private def act (kind : ActionKind) : Action := ⟨.player payer, kind⟩
private def foe (kind : ActionKind) : Action := ⟨.player opponent, kind⟩
private def side (kind : ActionKind) : Action := ⟨.player third, kind⟩

private def attack : CardDef :=
  { id := ⟨"Fixture Banish Attack"⟩
    front := {
      name := "Fixture Banish Attack", types := [.action], subtypes := [.attack]
      power := some 4, defense := some 3, cost := some { actionPoints := 1 } } }

private def drawn : CardDef :=
  { attack with id := ⟨"Fixture Drawn Card"⟩, front := { attack.front with name := "Fixture Drawn Card" } }

private def armor (name : String) (slot : Subtype) : CardDef :=
  { id := ⟨name⟩, front := { name, types := [.equipment], subtypes := [.evo, slot], defense := some 1 } }

private def blastRig : Option Bool := do
  let rig := PEN.PEN_064_R
  let chest := armor "Fixture Evo Chest" .chest
  let arms := armor "Fixture Evo Arms" .arms
  let s := board [rig, chest, arms]
  let (s, _) ← placeCard s payer .chest chest
  let (s, armId) ← placeCard s payer .arms arms
  let (s, _) ← placeCard s payer .banished arms
  let (s, _) ← placeCard s opponent .arms arms
  let (s, card) ← placeInHand s payer rig
  let attacking ← runActions s (act (.playCard card) :: passBoth ++ passBoth)
  let link ← attacking.combat.bind CombatChain.activeLink?
  let reduced := (destroyObject attacking armId).1
  return rig.wfBool && rig.front.keywords.contains .boost &&
    linkAttackPower attacking link == 3 && linkAttackPower reduced link == 2

#guard blastRig == some true

private def starfieldTouch : Option Bool := do
  let gear := OMN.OMN_250
  let orb := OMN.Meta.OMN_003_meta
  let other := { orb with id := ⟨"Fixture Untap Wrong Orb"⟩, front := { orb.front with name := "Wrong Orb" } }
  let s := board [gear, orb, other]
  let (s, gauntlets) ← placeCard s payer .arms gear
  let (s, ownOrb) ← placeCard s payer .weapon orb
  let (s, opposingOrb) ← placeCard s opponent .weapon orb
  let (s, wrong) ← placeCard s payer .weapon other
  let tapped := [ownOrb, opposingOrb, wrong].foldl (fun s id =>
    updateSingleObject s id (fun object => { object with tapped := true })) s
  let paid ← runActions tapped [act (.activateAbility gauntlets 0 none)]
  let (settled, events) ← (step 64 (← runActions paid [act .pass]) (foe .pass)).toOption
  return gear.wfBool && (paid.locate gauntlets).isNone &&
    (paid.poolOf payer).resources == 3 && (paid.poolOf payer).actionPoints == 3 &&
    events.contains (.untapped payer ownOrb) && (settled.obj? ownOrb).any (!·.tapped) &&
    (settled.obj? opposingOrb).any (·.tapped) && (settled.obj? wrong).any (·.tapped)

#guard starfieldTouch == some true

private def descend (cardCount : Nat) (reverse : Bool) : Option Bool := do
  let reaction := PEN.PEN_278_B
  let s := board [reaction, attack, drawn] true
  let (s, incoming) ← placeInHand s payer attack
  let (s, reactionId) ← placeInHand s payer reaction
  let (s, rival) ← placeInHand s opponent attack
  let (s, _) ← placeCard s third .deck drawn
  let (s, ids) ← (List.range cardCount).foldlM (fun (s, ids) _ => do
    let (s, id) ← placeInHand s third attack
    return (s, id :: ids)) (s, [])
  let passes := [act .pass, foe .pass, side .pass]
  let selecting ← runActions s [act (.playCard incoming)]
  let blocking ← runActions selecting (act (.pickHeroTarget third) :: passes ++ passes)
  let reactionWindow ← runActions blocking (side .defendDone :: passes)
  let reacting ← runActions reactionWindow [act (.playCard reactionId), act .pass, foe .pass]
  let (awaiting, firstEvents) ← (step 64 reacting (side .pass)).toOption
  let hand := awaiting.zone (.player third .hand)
  let order := if reverse then hand.reverse else hand
  let (settled, events) ← if 1 < cardCount then
    (step 64 awaiting ⟨.chance, .shuffleOrder order⟩).toOption
    else some (awaiting, firstEvents)
  let banished := settled.zone (.player third .banished)
  let resultingHand := settled.zone (.player third .hand)
  let banishEvent := events.any fun
    | .banished owner id false (some actor) => owner == third && actor == payer && banished.contains id
    | _ => false
  return reaction.wfBool && ((awaiting.pending.head?) == some (.chanceShuffle (.player third .hand))) ==
    (1 < cardCount) && banished.length == min 1 cardCount && banishEvent == (0 < cardCount) &&
    ((if reverse then ids.reverse else ids).head?.all fun selected => (settled.locate selected).isNone) &&
    resultingHand.length == max 1 cardCount &&
    (resultingHand.any fun id => (settled.cardDefOf? id).any (·.id == drawn.id)) &&
    (settled.zone (.player opponent .hand)) == [rival] &&
    (settled.zone (.player opponent .banished)).isEmpty && ids.length == cardCount

#guard [0, 1, 2].all fun count => [false, true].all fun reverse => descend count reverse == some true

end FabTest.EvoUntapAndRandomBanish

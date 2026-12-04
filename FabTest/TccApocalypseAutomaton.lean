module

import FabCards.TCC
import FabTest.CruSimulationFixtures
meta import FabCards.TCC
meta import FabTest.CruSimulationFixtures

namespace FabTest.TccApocalypseAutomaton

open Fab FabCards FabTest.CruSimulationFixtures

private def third : PlayerId := ⟨2⟩
private def hero : CardDef := {
  id := ⟨"Automaton test hero"⟩
  front := { name := "Automaton test hero", types := [.hero], intellect := some 4, life := some 30 } }
private def equippedEvo (name : String) (slot : Subtype) : CardDef := {
  id := ⟨name⟩, front := { name, types := [.equipment], subtypes := [.evo, slot] } }
private def evoHead := equippedEvo "Test head Evo" .head
private def evoChest := equippedEvo "Test chest Evo" .chest
private def block : CardDef := {
  id := ⟨"Automaton test block"⟩, front := {
    name := "Automaton test block", types := [.block], defense := some 2 } }
private def spectra : CardDef := {
  id := ⟨"Automaton test Spectra"⟩, front := {
    name := "Automaton test Spectra", types := [.instant], subtypes := [.aura],
    keywords := [.spectra], abilities := [.static_ none .self_ .mustBeAttackTarget] } }
private def attack := TCC.TCC_011_R
private def pummel := WTR.WTR_206_R
private def setup : GameState :=
  let active : GameState := {
    config := { format := .upf, mode := .upf 3 }, cards := ⟨[attack, hero, evoHead, evoChest, block, pummel, spectra]⟩,
    active := some payer, turn := 3, phase := .actionPhase, turnOrder := [payer, opponent, third],
    pending := [.priority payer 0] }
  (active.turnOrder.foldl (fun s player => s.setLife player 30) active).setPool payer
    { actionPoints := 1, resources := 3 }

private def passes : List Action := setup.turnOrder.map fun player => ⟨.player player, .pass⟩
private def own (kind : ActionKind) : Action := ⟨.player payer, kind⟩

private def multiTarget (boosted : Bool) : Option Bool := do
  let (s, card) ← placeInHand setup payer attack
  let unavailable := !canPlayCard s payer card
  let funded := if boosted then s.setPool payer { actionPoints := 1, resources := 5 } else s
  let (s, reactionCard) ← placeInHand funded payer pummel
  let (s, _) ← placeCard s payer .head evoHead
  let (s, _) ← placeCard s payer .chest evoChest
  let (s, _) ← placeCard s payer .hero hero
  let (s, firstHero) ← placeCard s opponent .hero hero
  let (s, secondHero) ← placeCard s third .hero hero
  let (s, blocker) ← placeInHand s opponent block
  let actions := [own (.playCard card), own (.pickShuffleCard (some secondHero)),
    own (.pickShuffleCard (some firstHero)), own (.pickShuffleCard none)]
  let defending ← runActions s (actions ++ passes ++ passes)
  let firstActs := legalActions defending
  let finishedFirst ← runActions defending [⟨.player opponent, .defendCard blocker⟩,
    ⟨.player opponent, .defendDone⟩]
  let secondActs := legalActions finishedFirst
  let reaction ← runActions finishedFirst (⟨.player third, .defendDone⟩ :: passes)
  let resolved ← if boosted then
    runActions reaction ([own (.playCard reactionCard), own (.pickMode 1)] ++ passes)
    else some reaction
  let damage ← runActions resolved passes
  let link ← damage.combat.bind CombatChain.activeLink?
  let recipients := damage.pendingTriggers.filterMap fun trigger => match trigger.effect with
    | .prim (.discardChoice (.seated player) _ _) => some player
    | _ => none
  let ordered ← if boosted then
    runActions damage (own (.pickTriggerStart payer) ::
      damage.pendingTriggers.map (fun trigger => own (.pickTrigger trigger.id)))
    else some damage
  return attack.wfBool && unavailable && firstActs.contains ⟨.player opponent, .defendDone⟩ &&
    secondActs.contains ⟨.player third, .defendDone⟩ && link.attackRecipients.length == 2 &&
    link.attackRecipients.contains (.hero opponent) && link.attackRecipients.contains (.hero third) &&
    (link.defendersAgainst (.hero opponent)).length == 1 && (link.defendersAgainst (.hero third)).isEmpty &&
    link.targetDamage == (if boosted then [(.hero opponent, 8), (.hero third, 10)]
        else [(.hero opponent, 4), (.hero third, 6)]) &&
    damage.lifeOf opponent == (if boosted then 22 else 26) && damage.lifeOf third == (if boosted then 20 else 24) &&
    link.damageDealt == (if boosted then 18 else 10) && link.hit &&
    (if boosted then recipients.length == 2 && recipients.contains opponent && recipients.contains third &&
      (ordered.zone .stack).length == 2 && ordered.pendingTriggers.isEmpty
     else recipients.isEmpty)

private def oneEvoIgnoresSpectra : Option Bool := do
  let (s, card) ← placeInHand setup payer attack
  let (s, _) ← placeCard s payer .head evoHead
  let (s, firstHero) ← placeCard s opponent .hero hero
  let (s, secondHero) ← placeCard s third .hero hero
  let (s, aura) ← placeCard s opponent .permanent spectra
  let choices ← runActions s [own (.playCard card)]
  let first := legalActions choices
  let selected ← runActions choices [own (.pickShuffleCard (some firstHero))]
  let entered ← runActions selected (own (.pickShuffleCard none) :: passes)
  let link ← entered.combat.bind CombatChain.activeLink?
  return first.contains (own (.pickShuffleCard (some firstHero))) &&
    first.contains (own (.pickShuffleCard (some secondHero))) &&
    !first.contains (own (.pickShuffleCard (some aura))) &&
    !(legalActions selected).contains (own (.pickShuffleCard (some secondHero))) &&
    link.attackRecipients == [.hero opponent] && entered.locate aura == some (.player opponent .permanent)

private def zeroTargets : Option Bool := do
  let (s, card) ← placeInHand setup payer attack
  let (s, _) ← placeCard s payer .head evoHead
  let (s, _) ← placeCard s opponent .hero hero
  let (s, _) ← placeCard s third .hero hero
  let (s, earlierAttack) ← addObject s .combatChain {
    kind := .card ⟨s.nextId⟩ attack.id, owner := payer, controller := payer,
    timestamp := ⟨s.nextTimestamp⟩ } .top
  let link : ChainLink := {
    linkId := ⟨1⟩, attacker := payer, defender := opponent, attack := some earlierAttack,
    attackLki := captureLki s earlierAttack payer }
  let openChain := { s with combat := some { step := .resolution, links := [link] } }
  let done ← runActions openChain ([own (.playCard card), own (.pickShuffleCard none)] ++ passes)
  let graveyard := (done.zone (.player payer .graveyard)).countP
    (fun id => (done.cardDefOf? id).any (·.id == attack.id))
  return done.combat.isNone && graveyard == 2 && (done.poolOf payer).resources == 0

#guard multiTarget false == some true
#guard multiTarget true == some true
#guard oneEvoIgnoresSpectra == some true
#guard zeroTargets == some true

end FabTest.TccApocalypseAutomaton

module

import FabCards.SUP
import FabTest.CruSimulationFixtures
meta import FabCards.SUP
meta import FabTest.CruSimulationFixtures

namespace FabTest.SuperSlamCharms

open Fab FabCards FabCards.SUP FabTest.CruSimulationFixtures

private def cards : List CardDef :=
  [SUP_007_Y, SUP_012_R, SUP_013_Y, SUP_021_R, SUP_026_Y, SUP_034_R, SUP_056_Y, SUP_066_B, SUP_068_Y, SUP_076_Y]

#guard cards.all CardDef.wfBool

private def attack : CardDef :=
  { WTR.WTR_203_R with id := ⟨"Super Slam test attack"⟩, front :=
      { WTR.WTR_203_R.front with power := some 6, cost := some { actionPoints := 1 }, keywords := [] } }

private def smallAttack : CardDef :=
  { attack with id := ⟨"Super Slam test small attack"⟩, front := { attack.front with power := some 2 } }

private def aura : CardDef :=
  { id := ⟨"Super Slam test aura"⟩
    front := { name := "Test Aura", types := [.action], subtypes := [.aura] } }

private def heroCard : CardDef :=
  { id := ⟨"Super Slam test hero"⟩, front :=
      { name := "Test Hero", types := [.hero], life := some 20,
        abilities := [.activated .instant false {} [] none false { body := .prim (.gainLife .controller (.const 1)) }] } }

private def gear : CardDef :=
  { id := ⟨"Super Slam test equipment"⟩, front :=
      { name := "Test Equipment", types := [.equipment], subtypes := [.head],
        abilities := heroCard.front.abilities } }

private def reviledAttack : CardDef :=
  { attack with id := ⟨"Super Slam inventory attack"⟩, front :=
      { attack.front with supertypes := [.talent .reviled] } }

private def board (life : Int := 20) : GameState :=
  let initial : GameState := {
    config := .ccDuel, cards := ⟨cards ++ [attack, reviledAttack, smallAttack, aura, heroCard, gear,
      SUP_067_R, SUP_239, SUP_241, TCC.TCC_105, TCC.TCC_107, SUP_195_R, SUP_196_Y, WTR.WTR_008_B]⟩,
    active := some payer, turn := 5, phase := .actionPhase, turnOrder := [payer, opponent],
    pending := [.priority payer 0] }
  ((initial.setLife payer life).setLife opponent 20).setPool payer { resources := 12, actionPoints := 5 }

private def act (kind : ActionKind) : Action := ⟨.player payer, kind⟩
private def other (kind : ActionKind) : Action := ⟨.player opponent, kind⟩

private def placeOnChain (s : GameState) (p : PlayerId) (card : CardDef) : Option (GameState × ObjId) :=
  addObject s .combatChain
    { kind := .card ⟨s.nextId⟩ card.id, owner := p, controller := p, timestamp := ⟨0⟩ } .top

private def tokenCount (s : GameState) (p : PlayerId) (card : CardDef) : Nat :=
  (s.zone (.player p .permanent)).countP fun id => (s.cardDefOf? id).any (·.id == card.id)

private def countIn (s : GameState) (p : PlayerId) (zone : ZoneKind) (card : CardDef) : Nat :=
  (s.zone (.player p zone)).countP fun id => (s.cardDefOf? id).any (·.id == card.id)

private def play (s : GameState) (card : CardDef) (choices : List Action := []) : Option GameState := do
  let (s, id) ← placeInHand s payer card
  runActions s (act (.playCard id) :: choices ++ passBoth)

private def numbskull (mode : Nat) (large : Bool) : Option Bool := do
  let s := createTokens board opponent TCC.TCC_105.id 1
  let (s, _) ← placeCard s payer .deck (if large then attack else smallAttack)
  let done ← play s SUP_007_Y [act (.pickMode mode)]
  let choosesEffects := mode == 7
  return (tokenCount done opponent TCC.TCC_105 == (if choosesEffects then 0 else 1)) &&
    done.crowdResponsesThisTurn.contains (payer, .cheer) == choosesEffects &&
    (done.zone (.player payer .pitch)).length == (if choosesEffects then 1 else 0) &&
    tokenCount done payer TCC.TCC_107 == (if choosesEffects && large then 1 else 0)

#guard numbskull 7 true == some true
#guard numbskull 7 false == some true
#guard numbskull 0 true == some true

private def thespian : Option Bool := do
  let (s, _) ← placeCard board payer .permanent aura
  let s := createTokens s opponent TCC.TCC_107.id 1
  let done ← play s SUP_013_Y [act (.pickMode 7)]
  return countIn done payer .hand aura == 1 && tokenCount done opponent TCC.TCC_107 == 0 &&
    done.crowdResponsesThisTurn.contains (payer, .cheer)

#guard thespian == some true

private def grit : Option Bool := do
  let resolved ← play board SUP_056_Y
  let attacked ← play resolved attack
  let changed := createTokens attacked payer SUP_241.id 2
  let opponentsOnly := createTokens attacked opponent SUP_241.id 3
  return activeAttackPower? attacked == some 7 && activeAttackPower? changed == some 9 &&
    activeAttackPower? opponentsOnly == some 7

#guard grit == some true

private def defendingState (s : GameState) (historical : Bool) : Option (GameState × ObjId) := do
  let (s, attacking) ← placeOnChain s opponent attack
  let (s, defender) ← placeOnChain s payer smallAttack
  let previous : ChainLink := {
    linkId := ⟨1⟩
    attacker := opponent
    defender := payer
    attack := some attacking
    attackLki := captureLki s attacking opponent
    defending := [defender]
    defendedActionCount := 1 }
  let (s, current) ← if historical then do
      let (s, later) ← placeOnChain s opponent attack
      let current := { previous with
        linkId := ⟨2⟩
        attack := some later
        attackLki := captureLki s later opponent
        defending := []
        defendedActionCount := 0 }
      pure (s, [current, previous])
    else some (s, [previous])
  return ({ s with combat := some { step := .reaction, links := current } }, defender)

private def shining (target : Bool) : Option Bool := do
  let (s, defender) ← defendingState board true
  let choices := if target then [act (.pickMode 1), act (.pickObjectTarget defender)] else [act (.pickMode 0)]
  let done ← play s SUP_034_R choices
  let link ← done.combat.bind fun chain => chain.links.find? (·.defending.contains defender)
  return done.crowdResponsesThisTurn.contains (payer, .cheer) &&
    cardDefenseOnLink done link defender == smallAttack.front.defense.getD 0 + (if target then 3 else 0)

#guard shining true == some true
#guard shining false == some true

private def neverGiveUp (cheered strict historical : Bool) : Option Bool := do
  let (s, defender) ← defendingState (board (if strict then 10 else 20)) historical
  let (s, source) ← placeCard s payer .graveyard SUP_026_Y
  let (s, _) ← placeCard s payer .deck attack
  let before := { s with crowdResponsesThisTurn := if cheered then [(payer, .cheer)] else [] }
  let activate := act (.activateAbility source 0 (some defender))
  if !cheered || !strict then return !(legalActions before).contains activate
  let done ← runActions before (activate :: passBoth)
  let link ← done.combat.bind fun chain => chain.links.find? (·.defending.contains defender)
  let bottom ← (done.zone (.player payer .deck)).getLast?
  return cardDefenseOnLink done link defender == smallAttack.front.defense.getD 0 + 3 &&
    (done.cardDefOf? bottom).any (·.id == SUP_026_Y.id) && (done.poolOf payer).resources == 10

#guard neverGiveUp true true false == some true
#guard neverGiveUp true true true == some true
#guard neverGiveUp false true false == some true
#guard neverGiveUp true false false == some true

private def goodCleanFight : Option Bool := do
  let (s, hero) ← placeCard board opponent .hero heroCard
  let (s, equipment) ← placeCard s opponent .head gear
  let (s, reaction) ← placeInHand s opponent WTR.WTR_008_B
  let (s, stolen) ← placeCard s opponent .permanent aura
  let s := updateSingleObject s stolen fun obj => { obj with controller := payer }
  let attacking ← play s SUP_021_R
  let defending ← runActions attacking passBoth
  let reacting ← runActions defending ([other .defendDone] ++ passBoth ++ [act .pass])
  let reactionAction := other (.playCard reaction)
  let attempted ← runActions reacting [reactionAction]
  return (reacting.characteristics hero).any (·.abilitiesLost) &&
    (reacting.characteristics stolen).any (·.abilitiesLost) &&
    !(reacting.characteristics equipment).any (·.abilitiesLost) &&
    (legalActions reacting).contains reactionAction &&
    (attempted.zone .stack).length == 1

#guard goodCleanFight == some true

private def outside (accept : Bool) : Option Bool := do
  let (s, card) ← placeInHand board payer SUP_066_B
  let (s, valid) ← placeCard s payer .inventory reviledAttack
  let (s, wrongTalent) ← placeCard s payer .inventory attack
  let (s, wrongOwner) ← placeCard s opponent .inventory reviledAttack
  let (announced, declaration) ← (step 64 s (act (.activateAbility card 0))).toOption
  let offered ← runActions announced passBoth
  let chosen ← if accept then runActions offered [act (.pickShuffleCard (some valid))] else some offered
  let (done, events) ← (step 64 chosen (act (.pickShuffleCard none))).toOption
  return declaration.contains (.madePublic payer card SUP_066_B.id) &&
    countIn done payer .graveyard SUP_066_B == 1 &&
    countIn done payer .hand reviledAttack == (if accept then 1 else 0) &&
    events.contains (.revealed payer valid reviledAttack.id) == accept &&
    !(legalActions offered).contains (act (.pickShuffleCard (some wrongTalent))) &&
    !(legalActions offered).contains (act (.pickShuffleCard (some wrongOwner)))

#guard outside true == some true
#guard outside false == some true

private def charmThreat (isCheater big discount : Bool) : Option Bool := do
  let card := if isCheater then SUP_068_Y else SUP_076_Y
  let token := if isCheater then SUP_239 else TCC.TCC_107
  let (s, hero) ← placeCard board opponent .hero heroCard
  let (s, discard) ← placeInHand s opponent smallAttack
  let (s, _) ← placeInHand s opponent attack
  let s := createTokens s opponent token.id 1
  let (s, attacker) ← placeOnChain s payer (if big then attack else smallAttack)
  let link : ChainLink := {
    linkId := ⟨1⟩
    attacker := payer
    defender := opponent
    attack := some attacker
    attackLki := captureLki s attacker payer }
  let s := { s with combat := some { step := .reaction, links := [link] } }
  let offered ← play s card [act (.pickMode 7), act (.pickHeroTarget opponent)]
  let done ← if isCheater && !big then some offered else
    runActions offered ([other (.pickMode (if discount then 1 else 0))] ++
      if discount then [other (.pickDiscardCard discard)] else [])
  let tookPenalty := !discount && (!isCheater || big)
  return tokenCount done payer token == 1 &&
    done.crowdResponsesThisTurn.contains (payer, .boo) &&
    done.lifeOf opponent == (if isCheater && tookPenalty then 18 else 20) &&
    (done.characteristics hero).any (·.abilitiesLost) == (!isCheater && tookPenalty)

#guard charmThreat true true false == some true
#guard charmThreat true true true == some true
#guard charmThreat true false false == some true
#guard charmThreat false true false == some true
#guard charmThreat false true true == some true

private def booFirst : Option Bool := do
  let (s, _) ← placeCard board opponent .hero heroCard
  let (s, attacking) ← placeOnChain s payer SUP_067_R
  let link : ChainLink := {
    linkId := ⟨1⟩
    attacker := payer
    defender := opponent
    attack := some attacking
    attackLki := captureLki s attacking payer }
  let s := { s with combat := some { step := .reaction, links := [link] } }
  let resolved ← play s SUP_068_Y [act (.pickMode 6), act (.pickHeroTarget opponent)]
  return activeAttackPower? s == some 4 && activeAttackPower? resolved == some 8 &&
    resolved.lifeOf opponent == 18

#guard booFirst == some true

private def cries (behind : Bool) : Option Bool := do
  let s := board (if behind then 10 else 20)
  let (s, first) ← placeCard s payer .graveyard SUP_195_R
  let (s, second) ← placeCard s payer .graveyard SUP_196_Y
  let attacked ← play s SUP_012_R
  let cheered ← resolveSingleTrigger attacked
  let defenders ← runActions cheered passBoth
  let reactions ← runActions defenders [other .defendDone]
  let hit ← runActions reactions (passBoth ++ passBoth)
  let resolved ← if behind then resolveSingleTrigger hit else some hit
  let correct := resolved.crowdResponsesThisTurn.contains (payer, .cheer) == behind &&
    (graveyardPlayCandidates resolved payer).contains first == behind &&
    (graveyardPlayCandidates resolved payer).contains second == behind
  if !behind then return correct
  let ready := { resolved with combat := none, pending := [.priority payer 0] }
  let (ready, later) ← placeCard ready payer .graveyard SUP_195_R
  let paid ← runActions ready [act (.playCard later)]
  return correct && (graveyardPlayCandidates ready payer).contains later &&
    !(graveyardPlayCandidates paid payer).contains first &&
    !(graveyardPlayCandidates paid payer).contains second

#guard cries true == some true
#guard cries false == some true

end FabTest.SuperSlamCharms

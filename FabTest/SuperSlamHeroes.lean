module

import FabCards.SUP
import FabTest.CruSimulationFixtures
meta import FabCards.SUP
meta import FabTest.CruSimulationFixtures

namespace FabTest.SuperSlamHeroes

open Fab FabCards FabCards.SUP FabTest.CruSimulationFixtures

private def cards : List CardDef :=
  [SUP_063, SUP_064, SUP_071, SUP_072, SUP_217_Y, SUP_245_B, SUP_251_B, SUP_255_B, SUP_257_R, SUP_259]

#guard cards.all CardDef.wfBool

private def attack : CardDef :=
  { id := ⟨"Super Slam hero attack"⟩
    front := {
      name := "Super Slam hero attack"
      types := [.action]
      subtypes := [.attack]
      power := some 3
      defense := some 3
      color := some .red
      cost := some { actionPoints := 1 } } }

private def hero : CardDef :=
  { id := ⟨"Super Slam other hero"⟩,
    front := { name := "Super Slam other hero", types := [.hero], supertypes := [.class_ .wizard] } }

private def driver : CardDef :=
  { id := ⟨"Super Slam test Hyper Driver"⟩,
    front := { name := "Hyper Driver", types := [.action], subtypes := [.item] } }

private def board : GameState :=
  let s : GameState := {
    config := .ccDuel
    cards := ⟨cards ++ [attack, hero, driver, WTR.WTR_115, SUP_239, SUP_241, TCC.TCC_105, TCC.TCC_107]⟩
    active := some payer, turn := 5, phase := .actionPhase, turnOrder := [payer, opponent],
    pending := [.priority payer 0] }
  ((s.setLife payer 20).setLife opponent 20).setPool payer { actionPoints := 3, resources := 10 }

private def act (kind : ActionKind) : Action := ⟨.player payer, kind⟩
private def other (kind : ActionKind) : Action := ⟨.player opponent, kind⟩
private def runEffect (s : GameState) (player : PlayerId) (effects : List Effect) :
    Option (GameState × List Event) :=
  (advance 64 { s with pending := [
    .run player ⟨0⟩ false [] effects, .flushTriggers, .priority payer 0] } []).toOption

private def kayo (card : CardDef) : Option Bool := do
  let (s, kayo) ← placeCard board payer .hero card
  let (s, hand) ← placeInHand s payer attack
  let onStack ← runActions s [act (.playCard hand)]
  let source ← (onStack.zone .stack).head?
  let buffed ← runActions onStack (act (.activateAbility kayo 1 (some source)) :: passBoth)
  let begun ← runActions buffed passBoth
  let affected : ContinuousEffect := {
    id := 1
    source := kayo
    controller := opponent
    target := .obj kayo
    op := .loseAllAbilities
    timestamp := ⟨0⟩ }
  let (booed, _) ← runEffect begun opponent [.prim (.crowdRespond (.player (.seated payer)) .boo)]
  let done ← resolveSingleTrigger booed
  return s.weaponZoneCapacity payer == 1 &&
    ({s with activeEffects := [affected]} : GameState).weaponZoneCapacity payer == 1 &&
    (buffed.characteristics source).any (·.basePower == some 6) &&
    activeAttackPower? begun == some 6 && (begun.obj? kayo).any (·.tapped) &&
    controlledPermanentCount done payer TCC.TCC_107.id == 1

private def lyath (card : CardDef) : Option Bool := do
  let (s, lyath) ← placeCard board payer .hero card
  let (s, hand) ← placeInHand s payer attack
  let (s, otherHand) ← placeInHand s opponent attack
  let announced ← runActions s [act (.playCard hand)]
  let source ← (announced.zone .stack).head?
  let sponsored ← runActions announced (act (.activateAbility lyath 2) :: passBoth)
  let done ← resolveSingleTrigger sponsored
  return (s.characteristics hand).any (·.basePower == some 3) &&
    (s.characteristics otherHand).any (·.basePower == some 3) &&
    (announced.characteristics source).any (fun live => live.basePower == some 2 && live.defense == some 2) &&
    (sponsored.obj? lyath).any (·.tapped) &&
    sponsored.crowdResponsesThisTurn.contains (payer, .boo) &&
    controlledPermanentCount done payer TCC.TCC_105.id == 1

private def lyathDefense (card : CardDef) : Option Bool := do
  let start := { board with active := some opponent, pending := [.priority opponent 0] }
  let (s, lyath) ← placeCard start payer .hero card
  let (s, guard) ← placeInHand s payer attack
  let (s, incoming) ← placeInHand s opponent attack
  let s := s.setPool opponent { actionPoints := 1 }
  let announced ← runActions s [other (.playCard incoming), other .pass]
  let booed ← runActions announced [act (.activateAbility lyath 2), act .pass, other .pass]
  let boon ← resolveSingleTrigger booed
  let defending ← runActions boon (passBoth.reverse ++ passBoth.reverse)
  let blocked ← runActions defending [act (.defendCard guard), act .defendDone]
  let link ← blocked.combat.bind CombatChain.activeLink?
  return linkTotalDefense blocked link == 3 &&
    link.defending.any (fun id => (blocked.characteristics id).any (·.baseDefense == some 2))

private def hornet (enemy : Bool) : Option Bool := do
  let (s, card) ← placeInHand board payer SUP_217_Y
  let player := if enemy then opponent else payer
  let (choosing, _) ← runEffect s player [.prim (.discardChoice (.seated payer) .any (.const 1))]
  let moved ← if choosing.pendingTriggers.isEmpty && (legalActions choosing).contains (act (.pickDiscardCard card)) then
    runActions choosing [act (.pickDiscardCard card)] else some choosing
  let done ← if enemy then resolveSingleTrigger moved else some moved
  return [SUP_239.id, SUP_241.id, TCC.TCC_105.id, TCC.TCC_107.id].all fun token =>
    controlledPermanentCount done payer token == (if enemy then 1 else 0)

private def bowWard (faceUp : Bool) : Option Bool := do
  let (s, arrow) ← placeCard board payer .arsenal SUP_257_R
  let s := updateSingleObject s arrow fun obj => { obj with faceDown := !faceUp }
  let activation := act (.activateAbility arrow 0)
  if !faceUp then return !(legalActions s).contains activation
  let shield ← runActions s (activation :: passBoth)
  let shot := Effect.prim (.dealDamage .arcane (.seated payer) (.const 2))
  let (first, _) ← runEffect shield opponent [shot]
  let (second, _) ← runEffect first opponent [shot]
  return first.lifeOf payer == 20 && second.lifeOf payer == 18 &&
    (shield.zone (.player payer .graveyard)).length == 1

private def arrowHit (qualifying : Bool) : Option Bool := do
  let bow : CardDef :=
    { id := ⟨"Super Slam test bow"⟩
      front := { name := "Super Slam test bow", types := [.weapon], subtypes := [.bow, .twoHanded] } }
  let ordinary : CardDef :=
    { id := ⟨"Super Slam ordinary hero"⟩
      front := { name := "Super Slam ordinary hero", types := [.hero] } }
  let start := { board with cards := ⟨board.cards.cards ++ [bow, ordinary]⟩ }
  let (s, _) ← placeCard start payer .weapon bow
  let (s, _) ← placeCard s opponent .hero (if qualifying then hero else ordinary)
  let (s, arrow) ← placeCard s payer .arsenal SUP_257_R
  let s := createTokens (createTokens s payer SUP_239.id 1) opponent SUP_239.id 1
  let defending ← runActions s (act (.playCard arrow) :: passBoth ++ passBoth)
  let hit ← runActions defending (other .defendDone :: passBoth ++ passBoth)
  if !qualifying then
    return hit.pendingTriggers.isEmpty && controlledPermanentCount hit opponent SUP_239.id == 1
  let choose ← resolveSingleTrigger hit
  let .chooseModal _ _ _ _ options _ :: _ := choose.pending | none
  let destroy ← options.findIdx? fun
    | .finishDestroyPermanentChoice .. => true
    | _ => false
  let declined ← runActions choose [act (.pickMode 0)]
  let done ← runActions choose [act (.pickMode destroy)]
  return options.length == 2 && controlledPermanentCount declined opponent SUP_239.id == 1 &&
    controlledPermanentCount done opponent SUP_239.id == 0 &&
    controlledPermanentCount done payer SUP_239.id == 1

private def modeCount (counters count : Nat) : Option Bool := do
  let (s, blade) ← placeCard board payer .weapon WTR.WTR_115
  let s := updateSingleObject s blade (·.addCounterVal .plusOnePower counters)
  let (s, held) ← placeInHand s payer SUP_251_B
  let defense ← runActions s (act (.attackWeapon blade) :: passBoth ++ passBoth)
  let reaction ← runActions defense (other .defendDone :: passBoth)
  let choices ← runActions reaction [act (.playCard held)]
  let modes := (legalActions choices).countP fun action => match action.kind with
    | .pickMode _ => true
    | _ => false
  return modes == count

private def hitGas : Option Bool := do
  let (s, first) ← placeCard board payer .banished driver
  let (s, second) ← placeCard s payer .banished driver
  let (s, third) ← placeCard s payer .banished driver
  let (s, _) ← placeCard s payer .banished attack
  let (s, _) ← placeCard s payer .deck attack
  let (s, gas) ← placeInHand s payer SUP_255_B
  let choosing ← runActions s (act (.playCard gas) :: passBoth)
  let choose (state : GameState) (id : ObjId) : Option GameState := do
    let .chooseModal _ _ _ _ options _ :: _ := state.pending | none
    let index ← options.findIdx? fun
      | .prim (.concealPublicCards (.choose _ selected))
      | .prim (.concealPublicCards (.finish _ selected)) => selected.getLast? == some id
      | _ => false
    runActions state [act (.pickMode index)]
  let one ← choose choosing first
  let two ← choose one second
  let done ← choose two third
  return [first, second, third].all (fun id => (done.obj? id).any (·.faceDown)) &&
    (done.poolOf payer).actionPoints == 5 && (done.zone (.player payer .hand)).length == 1

private def bait : Option Bool := do
  let (s, _) ← placeCard board payer .hero hero
  let (s, _) ← placeCard s opponent .hero hero
  let (s, owned) ← placeInHand s payer attack
  let (s, _) ← runEffect s opponent [.prim (.createToken (.seated payer) SUP_259.id 1)]
  let id ← (s.zone (.player payer .permanent)).head?
  let isBorrowed := (s.obj? id).any (fun object => object.owner == opponent && object.controller == payer)
  let blocking ← runActions s (act (.activateAbility id 1) :: passBoth ++ passBoth)
  let ready ← runActions blocking (other .defendDone :: passBoth)
  let strengthened ← runActions ready (act (.activateAbility id 2) :: passBoth)
  let resolving ← runActions strengthened (passBoth ++ passBoth)
  let finished ← resolveSingleTrigger resolving
  return isBorrowed && !(legalActions s).contains (act (.playCard owned)) &&
    activeAttackPower? strengthened == some 1 &&
    !(legalActions strengthened).contains (act (.activateAbility id 2)) &&
    strengthened.delayedTriggers.any (·.watch == .sourceAttackLinkResolves) &&
    finished.locate id == none && finished.lifeOf opponent == 19 &&
    (finished.poolOf payer).actionPoints == 3

private def hunt (correct : Bool) : Option Bool := do
  let (s, top) ← placeCard board payer .deck (if correct then attack else driver)
  let (s, hand) ← placeInHand s payer attack
  let (s, hidden) ← placeCard s payer .arsenal attack
  let (s, source) ← placeInHand s opponent SUP_245_B
  let (s, attacking) ← placeInHand s payer attack
  let s := s.setPool opponent { resources := 3 }
  let beforeBlock ← runActions s (act (.playCard attacking) :: passBoth ++ passBoth)
  let reaction ← runActions beforeBlock (other .defendDone :: passBoth ++ [act .pass])
  let waiting ← runActions reaction [other (.playCard source), other .pass, act .pass]
  let names ← resolveSingleTrigger waiting
  let .chooseModal _ _ _ _ options _ :: _ := names.pending | none
  let selected ← options.idxOf? (.prim (.nameCardForChain (some attack.front.name)))
  let (search, events) ← (step 64 names (other (.pickMode selected))).toOption
  if !correct then return events.contains (.revealed payer top driver.id) &&
    (search.zone (.player payer .deck)).contains top && search.pendingTriggers.isEmpty
  let choosing ← runActions search [other (.pickShuffleCard (some hand)), other (.pickShuffleCard (some hidden))]
  let finished ← if (legalActions choosing).contains (other (.pickShuffleCard none)) then
    runActions choosing [other (.pickShuffleCard none)] else some choosing
  return events.contains (.revealed payer top attack.id) &&
    (finished.zone (.player payer .banished)).length == 3 && finished.pendingTriggers.length == 3

#guard [SUP_063, SUP_064].all fun card => kayo card == some true
#guard [SUP_071, SUP_072].all fun card => lyath card == some true
#guard [SUP_071, SUP_072].all fun card => lyathDefense card == some true
#guard hornet true == some true
#guard hornet false == some true
#guard bowWard true == some true
#guard bowWard false == some true
#guard arrowHit true == some true
#guard arrowHit false == some true
#guard modeCount 0 4 == some true
#guard modeCount 1 6 == some true
#guard modeCount 5 1 == some true
#guard hunt false == some true
#guard hunt true == some true
#guard hitGas == some true
#guard bait == some true

end FabTest.SuperSlamHeroes

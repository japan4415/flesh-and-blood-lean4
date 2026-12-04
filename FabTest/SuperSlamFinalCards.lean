module

import FabCards.SUP
import FabCards.MPG
import FabCards.SEA
import FabTest.CruSimulationFixtures
meta import FabCards.SUP
meta import FabCards.MPG
meta import FabCards.SEA
meta import FabTest.CruSimulationFixtures

namespace FabTest.SuperSlamFinalCards

open Fab FabCards FabCards.SUP FabTest.CruSimulationFixtures

private def implementedCards : List CardDef :=
  [SUP_258_R, SUP_263_Y, SUP_264_R, SUP_266_Y, SUP_267_Y, SUP_268_B, SUP_269_R, MPG.SMP_032]

#guard implementedCards.all CardDef.wfBool

private def attack : CardDef :=
  { id := ⟨"sup-tail-attack"⟩
    front := {
      name := "Fixture attack"
      types := [.action]
      subtypes := [.attack]
      power := some 3
      defense := some 3
      cost := some { actionPoints := 1 } } }

private def aura : CardDef :=
  { id := ⟨"sup-tail-aura"⟩
    front := { name := "Fixture aura", types := [.action], subtypes := [.aura] } }

private def hero : CardDef :=
  { id := ⟨"sup-tail-hero"⟩, front := { name := "Fixture hero", types := [.hero] } }

private def bow : CardDef :=
  { id := ⟨"sup-tail-bow"⟩, front := { name := "Fixture bow", types := [.weapon], subtypes := [.bow] } }

private def board : GameState :=
  let s : GameState := {
    config := .ccDuel
    cards := ⟨implementedCards ++ [attack, aura, hero, bow, SUP_259, SUP_241, DTD.DTD_232, TCC.TCC_107,
      DYN.DYN_243, SEA.SEA_086_R]⟩
    active := some payer, turn := 5, phase := .actionPhase, turnOrder := [payer, opponent],
    pending := [.priority payer 0] }
  ((s.setLife payer 20).setLife opponent 20).setPool payer { actionPoints := 3, resources := 10 }

private def act (kind : ActionKind) : Action := ⟨.player payer, kind⟩
private def other (kind : ActionKind) : Action := ⟨.player opponent, kind⟩

private def runEffect (s : GameState) (player : PlayerId) (source : ObjId) (effects : List Effect) :
    Option GameState :=
  ((advance 64 { s with pending :=
    [.run player source false [] effects, .flushTriggers, .priority payer 0] } []).toOption).map Prod.fst

private def play (s : GameState) (id : ObjId) : Option GameState :=
  runActions s (act (.playCard id) :: passBoth)

private def selectOne (s : GameState) (id : ObjId) : Option GameState := do
  let selected ← runActions s [act (.pickShuffleCard (some id))]
  if (legalActions selected).contains (act (.pickShuffleCard none)) then
    runActions selected [act (.pickShuffleCard none)] else some selected

private def takeTheBait : Option Bool := do
  let (s, source) ← placeInHand board payer SUP_258_R
  let (s, selected) ← placeCard s payer .deck attack
  let (s, _) ← placeCard s payer .deck aura
  let search ← play s source
  let confirmed ← selectOne search selected
  let done ← match confirmed.pending with
    | .chanceShuffle zone :: _ => runActions confirmed [⟨.chance, .shuffleOrder (confirmed.zone zone)⟩]
    | _ => some confirmed
  let top ← (done.zone (.player payer .deck)).head?
  let bait ← (done.zone (.player opponent .permanent)).head?
  return !(legalActions search).contains (act (.pickShuffleCard none)) &&
    (done.objectFace? top).any (·.name == attack.front.name) &&
    (done.obj? bait).any (fun object => object.kind.cardId? == some SUP_259.id &&
      object.owner == payer && object.controller == opponent)

private def tranquilDomain (actionPhaseStart : Bool) : Option Bool := do
  let (s, previous) ← placeCard board opponent .permanent aura
  let (s, _) ← placeCard s opponent .deck attack
  let entering ← if actionPhaseStart then do
    let (s, _) ← placeCard s payer .permanent SUP_263_Y
    ((advance 64 { s with pending := [.actionPhaseStart payer] } []).toOption).map Prod.fst
  else do
    let (s, held) ← placeInHand s payer SUP_263_Y
    play s held
  let [trigger] := entering.pendingTriggers | none
  let source ← (entering.zone (.player payer .permanent)).head?
  let choice ← runActions entering [act (.pickTriggerStart payer)]
  let resolve := act (.pickTrigger trigger.id none (some previous))
  let done ← runActions choice (resolve :: passBoth)
  let bottom ← (done.zone (.player opponent .deck)).getLast?
  return !(legalActions choice).contains (act (.pickTrigger trigger.id none (some source))) &&
    (done.objectFace? bottom).any (·.name == aura.front.name) &&
    (done.zone (.player payer .permanent)).contains source

private def lightUpAttack : Option Bool := do
  let (s, target) ← placeCard board opponent .hero hero
  let (s, held) ← placeInHand s payer SUP_264_R
  let done ← runActions s (act (.playCard held) :: act (.pickObjectTarget target) :: passBoth)
  return done.lifeOf opponent == 14

private def lightUpShield : Option Bool := do
  let (s, targeted) ← placeCard board opponent .permanent aura
  let (s, untargeted) ← placeCard s opponent .permanent aura
  let (s, held) ← placeInHand s payer SUP_264_R
  let (s, earth) ← placeInHand s payer SUP_263_Y
  let started ← runActions s [act (.activateAbility held 0 (some targeted))]
  let paid ← selectOne started earth
  let shielded ← runActions paid passBoth
  let bolt := Effect.prim (.dealDamage .arcane (.seated payer) (.const 4))
  let otherSource ← runEffect shielded opponent untargeted [bolt]
  let generic := Effect.prim (.dealDamage .generic (.seated payer) (.const 2))
  let otherKind ← runEffect otherSource opponent targeted [generic]
  let prevented ← runEffect otherKind opponent targeted [bolt]
  let spent ← runEffect prevented opponent targeted [bolt]
  return (shielded.zone (.player payer .graveyard)).length == 2 &&
    otherSource.lifeOf payer == 16 && otherKind.lifeOf payer == 14 &&
    prevented.lifeOf payer == 14 && spent.lifeOf payer == 12

private def beacon : Option Bool := do
  let (s, _) ← placeCard board opponent .hero hero
  let (s, held) ← placeInHand s payer SUP_266_Y
  let (s, first) ← placeCard s payer .soul attack
  let (s, second) ← placeCard s payer .soul attack
  let (s, third) ← placeCard s payer .soul attack
  let (s, another) ← placeCard s opponent .soul attack
  let s := { s with combat := some { step := .resolution } }
  let banish (id : ObjId) := Effect.prim (.banish (.declared id) false)
  let otherBanish ← runEffect s opponent another [banish another]
  let beforeAttack ← runEffect otherBanish payer held ([first, second, third].map banish)
  let declared ← play beforeAttack held
  let [trigger] := declared.pendingTriggers | none
  let choice ← runActions declared [act (.pickTriggerStart payer), act (.pickTrigger trigger.id)]
  let .chooseTriggerMode _ _ chosen :: _ := choice.pending | none
  let threeVigors := Effect.seqL (List.replicate 3 (.prim (.createToken .controller TCC.TCC_107.id 1)))
  let index ← chosen.modes.idxOf? threeVigors
  let done ← runActions choice (act (.pickMode index) :: passBoth)
  return chosen.modes.length == 27 && controlledPermanentCount done payer TCC.TCC_107.id == 3

private def gallow : Option Bool := do
  let (s, ally) ← placeCard board payer .permanent SUP_267_Y
  let (s, discard) ← placeInHand s payer SUP_267_Y
  let started ← runActions s [act (.activateAbility ally 1)]
  let paid ← selectOne started discard
  let done ← runActions paid passBoth
  return (done.obj? ally).any (·.tapped) && (done.zone (.player payer .graveyard)).length == 1 &&
    done.activeEffects.any fun effect => effect.controller == payer &&
      effect.op == .suppressOpponentsAttackHitTriggers

private def catchOfTheDay : Option Bool := do
  let (s, _) ← placeCard board opponent .hero hero
  let (s, _) ← placeCard s payer .weapon bow
  let (s, held) ← placeInHand s payer SUP_268_B
  let (s, arrow) ← placeCard s payer .arsenal SEA.SEA_086_R
  let s := updateSingleObject s arrow fun object => { object with faceDown := false }
  let (s, _) ← placeInHand s opponent attack
  let (s, _) ← placeInHand s opponent attack
  let buffed ← play s held
  let defending ← runActions buffed (act (.playCard arrow) :: passBoth ++ passBoth)
  let hit ← runActions defending (other .defendDone :: passBoth ++ passBoth)
  return activeAttackPower? defending == SEA.SEA_086_R.front.power.map (fun power => (power + 2).toNat) &&
    hit.pendingTriggers.length == 2

private def painfulPassage (mode : Nat) : Option Bool := do
  let (s, held) ← placeInHand board payer SUP_269_R
  let (s, selected) ← placeInHand s payer attack
  let (s, untouched) ← placeCard s payer .banished attack
  let choose ← play s held
  let modes ← selectOne choose selected
  let done ← runActions modes [act (.pickMode mode)]
  let target ← (done.zone (.player payer .banished)).find? (· != untouched)
  let expected := if mode == 0 then EffectOp.addPower 3 else .grantKeyword .goAgain
  return done.activeEffects.any (fun effect => effect.target == .playTrackedCard target && effect.op == expected) &&
    !(done.activeEffects.any (·.target == .playTrackedCard untouched))

private def tremor : Option Bool := do
  let s := { board with
    config := { format := .upf, mode := .upf 2, smashPalace := true }
    phase := .startPhase
    pending := [] }
  let (s, _) ← addObject s .eventDeck {
    kind := .card ⟨100⟩ MPG.SMP_032.id
    owner := payer, controller := payer, timestamp := ⟨0⟩, faceDown := true } .bottom
  let (opened, _) ← (advance 64 { s with pending := [.actionPhaseStart payer] } []).toOption
  let resolved ← runActions opened passBoth
  let eventReturned := (resolved.zone .eventDeck).any fun id =>
    (resolved.cardDefOf? id).any (·.id == MPG.SMP_032.id) && (resolved.obj? id).any (·.faceDown)
  let done ← runEffect resolved opponent ⟨0⟩ [
    .prim (.createToken .controller SUP_241.id 2),
    .prim (.createToken .controller TCC.TCC_107.id 1) ]
  return eventReturned && controlledPermanentCount done payer DYN.DYN_243.id == 2 &&
    controlledPermanentCount done opponent SUP_241.id == 3 &&
    controlledPermanentCount done opponent TCC.TCC_107.id == 2

#guard takeTheBait == some true
#guard tranquilDomain false == some true
#guard tranquilDomain true == some true
#guard lightUpAttack == some true
#guard lightUpShield == some true
#guard beacon == some true
#guard gallow == some true
#guard catchOfTheDay == some true
#guard painfulPassage 0 == some true
#guard painfulPassage 1 == some true
#guard tremor == some true

end FabTest.SuperSlamFinalCards

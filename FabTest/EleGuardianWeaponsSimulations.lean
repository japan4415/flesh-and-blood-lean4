module

import FabTest.CruSimulationFixtures
import FabCards.ThroughEle
meta import FabTest.CruSimulationFixtures
meta import FabCards.ThroughEle

/-! # Tales of Aria Guardian hero and weapon pitch conditions -/

namespace FabTest.EleGuardianWeaponsSimulations

open Fab FabTest.CruSimulationFixtures

private def table (cards : List CardDef) (life : Int := 20) : GameState :=
  let board : GameState :=
    { config := GameConfig.ccDuel, cards := ⟨cards⟩, turn := 3, active := some payer
      turnOrder := [payer, opponent], phase := .actionPhase, pending := [.priority payer 0] }
  ((board.setLife payer life).setLife opponent 20).setPool payer { actionPoints := 1 }

private def fuel (name : String) (pitch : Nat) (tags : List Talent) : CardDef :=
  { id := ⟨name⟩
    front := { name, types := [.action], supertypes := tags.map Supertype.talent
               pitch := some pitch, color := some (if pitch == 1 then .red else if pitch == 2 then .yellow else .blue) } }

private def paidWith (state : GameState) (player : PlayerId) (events : List Event) (talent : Talent) : Bool :=
  events.any fun
    | .pitched owner id _ _ => owner == player &&
        (state.characteristics id).any (·.supertypes.contains (.talent talent))
    | _ => false

-- ELE001–ELE002 read only the cards pitched while paying for this reaction.
-- Earth and Ice may independently add effects to the same activation.
private def oldhimScenario (life : Int) (earth ice : Bool) : Option Bool := do
  let hero ← FabCards.throughEleDB.find? ⟨if life == 20 then "ELE_002" else "ELE_001"⟩
  let threat : CardDef :=
    { id := ⟨"simulation-attack-into-pitch-reaction"⟩
      front := { name := "Test hero reaction attack", types := [.action], subtypes := [.attack],
                 power := some 5, cost := some { actionPoints := 1 } } }
  let first := fuel "Test first defense pitch" 1 (if earth then [.earth] else [])
  let second := fuel "Test second defense pitch" 2 (if ice then [.ice] else [])
  let prior := fuel "Test unrelated earlier pitch" 3 [.earth, .ice]
  let base := ((table [hero, threat, first, second, prior] life).setPool payer {}).setPool opponent { actionPoints := 1 }
  let (withHero, source) ← placeCard { base with active := some opponent, pending := [.priority opponent 0] }
    payer .hero hero
  let (withFirst, red) ← placeInHand withHero payer first
  let (withSecond, yellow) ← placeInHand withFirst payer second
  let (withPrior, _) ← placeCard withSecond payer .pitch prior
  let (withThreat, attackId) ← placeInHand withPrior opponent threat
  let (withHand, toDeck) ← placeInHand withThreat opponent threat
  let (ready, top) ← placeCard withHand opponent .deck prior
  let beforeAttack := { ready with pending := [.priority payer 0] }
  let rival := passBoth.reverse
  let defending ← runActions ready (⟨.player opponent, .playCard attackId⟩ :: (rival ++ rival))
  let reacting ← runActions defending (⟨.player payer, .defendDone⟩ :: rival ++ [⟨.player opponent, .pass⟩])
  let activate : Action := ⟨.player payer, .activateAbility source 0 none⟩
  let started ← runActions reacting [activate]
  let pitch (id : ObjId) : Action := ⟨.player payer, .pitchCard id⟩
  let (partlyPaid, firstEvents) ← (step 64 started (pitch red)).toOption
  let (paid, secondEvents) ← (step 64 partlyPaid (pitch yellow)).toOption
  let actual := firstEvents ++ secondEvents
  let hadEarth := paidWith paid payer actual .earth
  let hadIce := paidWith paid payer actual .ice
  let onResolve ← runActions paid passBoth
  let returned ← if hadIce then runActions onResolve [⟨.player opponent, .handToDeckPick toDeck⟩] else some onResolve
  let damaged ← runActions returned rival
  let deck := damaged.zone (.player opponent .deck)
  return !(legalActions beforeAttack).contains activate && !(legalActions defending).contains activate &&
    (legalActions reacting).contains activate &&
    hadEarth == earth && hadIce == ice &&
    (paid.poolOf payer).resources == 0 && (paid.zone (.player payer .pitch)).length == 3 &&
    !(legalActions paid).contains activate &&
    damaged.lifeOf payer == life - (if earth then 3 else 5) &&
    damaged.lifeOf opponent == 20 && deck.length == (if ice then 2 else 1) &&
    deck.getLast? == some top &&
    (damaged.locate toDeck == some (.player opponent .hand)) == !ice

#guard [40, 20].all fun life => [true, false].all fun earth => [true, false].all fun ice =>
  oldhimScenario life earth ice == some true

-- ELE003 grants the hit trigger only from an Ice pitch used to pay for the
-- weapon. A blocked attack does not create a token.
private def wailScenario (ice hit usePitch : Bool) : Option Bool := do
  let weapon ← FabCards.throughEleDB.find? ⟨"ELE_003"⟩
  let token ← FabCards.throughEleDB.find? ⟨"ELE_111"⟩
  let offered := fuel "Test weapon payment" 3 (if ice then [.ice] else [.earth])
  let earlier := fuel "Test earlier ice pitch" 3 [.ice]
  let wall := { earlier with front := { earlier.front with defense := some 4 } }
  let pool : AssetPool := { actionPoints := 1, resources := if usePitch then 0 else 3 }
  let initial := (table [token, weapon, offered, wall]).setPool payer pool
  let (equipped, source) ← placeCard initial payer .weapon weapon
  let (holding, payment) ← placeInHand equipped payer offered
  let (paying, _) ← placeCard holding payer .pitch wall
  let (ready, guardCard) ← placeInHand paying opponent wall
  let swing : Action := ⟨.player payer, .attackWeapon source⟩
  let started ← runActions ready [swing]
  let (paid, events) ← if usePitch then
      (step 64 started ⟨.player payer, .pitchCard payment⟩).toOption
    else some (started, [])
  let suppliesIce := paidWith paid payer events .ice
  let defending ← runActions paid (passBoth ++ passBoth)
  let link ← defending.combat.bind CombatChain.activeLink?
  let guarded ← if hit then some defending else runActions defending [⟨.player opponent, .defendCard guardCard⟩]
  let damaged ← runActions guarded (⟨.player opponent, .defendDone⟩ :: (passBoth ++ passBoth))
  let rewarded ← if suppliesIce && hit then do
      let [trigger] ← some damaged.pendingTriggers | none
      runActions damaged
        ([⟨.player payer, .pickTriggerStart payer⟩, ⟨.player payer, .pickTrigger trigger.id⟩] ++ passBoth)
    else some damaged
  return suppliesIce == (ice && usePitch) && linkAttackPower defending link == 4 &&
    damaged.lifeOf opponent == (if hit then 16 else 20) &&
    (paid.poolOf payer).resources == 0 && (paid.poolOf payer).actionPoints == 0 &&
    (rewarded.zone (.player opponent .permanent)).length == (if ice && hit && usePitch then 1 else 0) &&
    ((rewarded.zone (.player opponent .permanent)).all fun id =>
      (rewarded.cardDefOf? id).any (·.id == token.id)) &&
    (rewarded.zone (.player payer .permanent)).isEmpty

#guard [true, false].all fun ice => [true, false].all fun hit => [true, false].all fun usePitch =>
  wailScenario ice hit usePitch == some true

end FabTest.EleGuardianWeaponsSimulations

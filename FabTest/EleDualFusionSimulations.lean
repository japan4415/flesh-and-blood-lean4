module

import FabTest.EleFusionFixtures
import FabCards.ELE
meta import FabTest.EleFusionFixtures
meta import FabCards.ELE

/-! # Tales of Aria optional combinations of two Fusion talents -/

namespace FabTest.EleDualFusionSimulations

open Fab FabTest.CruSimulationFixtures FabTest.EleFusionFixtures

private inductive Choice where
  | decline | first | second | separate | dual
  deriving BEq

private def Choice.cards (choice : Choice) (a b dual : ObjId) : List ObjId :=
  match choice with
  | .decline => []
  | .first => [a]
  | .second => [b]
  | .separate => [a, b]
  | .dual => [dual]

private def Choice.hasFirst (choice : Choice) : Bool :=
  choice == .first || choice == .separate || choice == .dual

private def Choice.hasSecond (choice : Choice) : Bool :=
  choice == .second || choice == .separate || choice == .dual

private def board (cards : List CardDef) : GameState :=
  let initial : GameState :=
    { config := GameConfig.ccDuel, cards := ⟨cards⟩, turn := 3, active := some payer
      turnOrder := [payer, opponent], phase := .actionPhase, pending := [.priority payer 0] }
  ((initial.setLife payer 30).setLife opponent 30).setPool payer { resources := 3, actionPoints := 4 }

private def material (name : String) (tags : List Talent) : CardDef :=
  { id := ⟨name⟩, front := { name, types := [.action], supertypes := tags.map Supertype.talent } }

private def revealTags (state : GameState) (events : List Event) (talent : Talent) : Bool :=
  events.any fun
    | .revealed player id _ =>
      player == payer && (state.objectFace? id).any (fun face => face.supertypes.contains (.talent talent))
    | _ => false

-- ELE091 accepts either talent or both, and applies the corresponding
-- continuous benefits to multiple attack action cards, excluding weapons.
private def fulminate (choice : Choice) : Option Bool := do
  let spell : CardDef :=
    { id := ⟨"simulation-alternative-dual-fusion-buff"⟩
      front := { name := "Test selectable talent buffs", types := [.action], keywords := [.goAgain],
                 cost := some { resources := 2, actionPoints := 1 }, defense := some 2 } }
  let e := material "Test source of Earth bonus" [.earth]
  let l := material "Test source of Lightning bonus" [.lightning]
  let both := material "Test single source of both bonuses" [.earth, .lightning]
  let wrong := material "Test unrelated Ice source" [.ice]
  let card : CardDef :=
    { id := ⟨"simulation-recurring-fusion-buff-attack"⟩
      front := { name := "Test attack action receiving both bonuses", types := [.action], subtypes := [.attack],
                 cost := some { actionPoints := 1 }, power := some 2 } }
  let blade : CardDef :=
    { id := ⟨"simulation-recurring-fusion-buff-weapon"⟩
      front := { name := "Test weapon excluded from both bonuses", types := [.weapon], subtypes := [.oneHanded],
                 power := some 2, abilities := [.activated .action true {} [] none false { body := .prim .weaponAttack }] } }
  let (armed, sword) ← placeCard (board [spell, e, l, both, wrong, card, blade]) payer .weapon blade
  let (holding, id) ← placeInHand armed payer spell
  let (withEarth, earth) ← placeInHand holding payer e
  let (withLightning, lightning) ← placeInHand withEarth payer l
  let (withBoth, dual) ← placeInHand withLightning payer both
  let (withWrong, ice) ← placeInHand withBoth payer wrong
  let (withFirst, first) ← placeInHand withWrong payer card
  let (withSecond, second) ← placeInHand withFirst payer card
  let (ready, third) ← placeInHand withSecond payer card
  let kinds := [Supertype.talent .earth, .talent .lightning]
  let (paid, events) ← playWithFusion ready payer id kinds false (choice.cards earth lightning dual)
  let layer ← (paid.zone .stack).head?
  let prepared ← runActions paid passBoth
  let scope := ModScope.allMatching .controller .attackAction
  let playsEarth := revealTags paid events .earth
  let playsLightning := revealTags paid events .lightning
  let power := if playsEarth then applyChainLinkMod prepared payer layer [] scope (.addPower (.const 3)) .thisTurn
    else prepared
  let empowered := if playsLightning then applyChainLinkMod power payer layer [] scope (.grantKeyword .goAgain) .thisTurn
    else power
  let observe (state : GameState) (action : Action) : Option (GameState × Nat × Bool) := do
    let defending ← runActions state (action :: (passBoth ++ passBoth))
    let link ← defending.combat.bind CombatChain.activeLink?
    let finished ← runActions defending (⟨.player opponent, .defendDone⟩ :: (passBoth ++ passBoth ++ passBoth ++ passBoth))
    return (finished, linkAttackPower defending link, linkHasKeyword defending link .goAgain)
  let play := fun id => Action.mk (.player payer) (.playCard id)
  let (before, weaponPower, weaponAgain) ← observe empowered ⟨.player payer, .attackWeapon sword⟩
  let (afterFirst, powerA, againA) ← observe before (play first)
  let (afterSecond, powerB, againB) ← observe afterFirst (play second)
  let expired := { afterSecond.finishTurnEffects with turn := afterSecond.turn + 1 }
  let (finished, powerC, againC) ← observe expired (play third)
  let expected := if choice.hasFirst then 5 else 2
  return playsEarth == choice.hasFirst && playsLightning == choice.hasSecond &&
    (playWithFusion ready payer id kinds false [ice]).isNone &&
    (playWithFusion ready payer id kinds false [earth, earth]).isNone &&
    (prepared.poolOf payer).resources == 1 && (prepared.poolOf payer).actionPoints == 4 &&
    weaponPower == 2 && !weaponAgain && powerA == expected && powerB == expected &&
    againA == choice.hasSecond && againB == choice.hasSecond && powerC == 2 && !againC &&
    finished.lifeOf opponent == 26 - 2 * Int.ofNat expected

#guard [.decline, .first, .second, .separate, .dual].all fun choice => fulminate choice == some true

-- ELE092 presents the payment independently of the Lightning damage,
-- and the two selected benefits remain available across successive attacks.
private def flashfreeze (choice : Choice) (funded accept hit : Bool) : Option Bool := do
  let spell : CardDef :=
    { id := ⟨"simulation-dual-fusion-payment-and-hit"⟩
      front := { name := "Test setup for conditional attack effects", types := [.action], keywords := [.goAgain],
                 cost := some { resources := 1, actionPoints := 1 }, defense := some 2 } }
  let ice := material "Test Ice selection" [.ice]
  let lightning := material "Test Lightning selection" [.lightning]
  let both := material "Test dual Ice and Lightning selection" [.ice, .lightning]
  let attack : CardDef :=
    { id := ⟨"simulation-repeated-use-of-flash-freeze"⟩
      front := { name := "Test qualifying attack", types := [.action], subtypes := [.attack],
                 cost := some { actionPoints := 1 }, power := some 5, defense := some 1 } }
  let wall : CardDef :=
    { id := ⟨"simulation-freeze-defender"⟩
      front := { name := "Test block for freeze", types := [.action], defense := some (if hit then 1 else 8) } }
  let initial := (board [spell, ice, lightning, both, attack, wall]).setPool opponent
    { resources := if funded then 4 else 0 }
  let (holding, source) ← placeInHand initial payer spell
  let (withIce, a) ← placeInHand holding payer ice
  let (withLightning, b) ← placeInHand withIce payer lightning
  let (withBoth, d) ← placeInHand withLightning payer both
  let (withFirst, first) ← placeInHand withBoth payer attack
  let (withSecond, second) ← placeInHand withFirst payer attack
  let (withThird, third) ← placeInHand withSecond payer attack
  let (withWall, wallA) ← placeInHand withThird opponent wall
  let (withMore, wallB) ← placeInHand withWall opponent wall
  let (ready, another) ← placeInHand withMore opponent attack
  let (paid, events) ← playWithFusion ready payer source [.talent .ice, .talent .lightning]
    false (choice.cards a b d)
  let state ← runActions paid passBoth
  let choseIce := revealTags paid events .ice
  let choseLightning := revealTags paid events .lightning
  let observe (state : GameState) (id : ObjId) (defender : Option ObjId) :
      Option (GameState × Bool × Bool) := do
    let incoming ← runActions state (⟨.player payer, .playCard id⟩ :: passBoth)
    let link ← incoming.combat.bind CombatChain.activeLink?
    let live ← link.attack
    let now := state.turn == ready.turn
    let canPay := choseIce && now && (incoming.poolOf opponent).resources >= 2
    let offer := Frame.run opponent live false [] [.may .nop .nop]
    let asking ← if canPay then
        ((advance 64 { incoming with pending := offer :: incoming.pending } []).toOption).map Prod.fst
      else some incoming
    let picked ← if canPay then runActions asking [⟨.player opponent, .pickMay accept⟩] else some asking
    let collected ← if canPay && accept then spendAssetCost picked opponent { resources := 2 } else some picked
    let hasDominate := choseIce && now && !(canPay && accept)
    let icy := if hasDominate then
      applyChainLinkMod collected payer live [] .self_ (.grantKeyword .dominate) .thisChainLink else collected
    let shock := Effect.prim (.dealDamage .physical (.seated opponent) (.const 3))
    let staged := if choseLightning && now then
      applyChainLinkMod icy payer live [] .self_ (.grantTrigger .onHit none shock) .thisChainLink else icy
    let defense ← runActions staged passBoth
    let current ← defense.combat.bind CombatChain.activeLink?
    let declaration := defender.toList.map (fun object => Action.mk (.player opponent) (.defendCard object))
    let guarding ← runActions defense declaration
    let allowed := (legalActions guarding).contains ⟨.player opponent, .defendCard another⟩
    let damaged ← runActions guarding (⟨.player opponent, .defendDone⟩ :: (passBoth ++ passBoth))
    let earned := choseLightning && now && (hit || defender.isNone)
    let settled ← if earned then do
      let [reward] ← some damaged.pendingTriggers | none
      runActions damaged ([⟨.player payer, .pickTriggerStart payer⟩, ⟨.player payer, .pickTrigger reward.id⟩] ++ passBoth)
      else some damaged
    let finished ← runActions settled (passBoth ++ passBoth)
    return (finished, linkHasKeyword defense current .dominate,
      allowed == (!(hasDominate && defender.isSome)) && damaged.pendingTriggers.length == (if earned then 1 else 0))
  let (one, dominateA, correctA) ← observe state first (some wallA)
  let (two, dominateB, correctB) ← observe one second (some wallB)
  let tomorrow := { two.finishTurnEffects with turn := two.turn + 1 }
  let (finished, dominateC, correctC) ← observe tomorrow third none
  let expects := choice.hasFirst && !(funded && accept)
  let damage := if hit then 8 + (if choice.hasSecond then 6 else 0) else 0
  return choseIce == choice.hasFirst && choseLightning == choice.hasSecond &&
    dominateA == expects && dominateB == expects && !dominateC && correctA && correctB && correctC &&
    (finished.poolOf opponent).resources == (if funded && !(choice.hasFirst && accept) then 4 else 0) &&
    (paid.poolOf payer).resources == 2 && finished.lifeOf opponent == 25 - damage

#guard [.decline, .first, .second, .separate, .dual].all fun choice =>
  [true, false].all fun funded => [true, false].all fun accept => [true, false].all fun hit =>
    flashfreeze choice funded accept hit == some true

-- ELE093 adds the counter before checking the target hero's equipment.
-- Payment is offered before the caster selects an eligible permanent.
private def exposed (choice : Choice) (funded accepts otherZero : Bool) : Option Bool := do
  let instant := FabCards.ELE.ELE_093_B
  let e := material "Test Earth selection" [.earth]
  let i := material "Test Ice selection" [.ice]
  let both := material "Test both Earth and Ice" [.earth, .ice]
  let armor (name : String) (slot : Subtype) (defense : Int) : CardDef :=
    { id := ⟨name⟩, front := { name, types := [.equipment], subtypes := [slot], defense := some defense } }
  let nearZero := armor "Test equipment made vulnerable by Earth" .head 1
  let other := armor "Test separate eligible or ineligible item" .arms (if otherZero then 0 else 2)
  let outsider := armor "Test zero defense under different control" .head 0
  let initial := (board [instant, e, i, both, nearZero, other, outsider]).setPool opponent
    { resources := if funded then 2 else 0 }
  let (holding, source) ← placeInHand initial payer instant
  let (withEarth, a) ← placeInHand holding payer e
  let (withIce, b) ← placeInHand withEarth payer i
  let (withBoth, d) ← placeInHand withIce payer both
  let (withNearZero, head) ← placeCard withBoth opponent .head nearZero
  let (withOther, arm) ← placeCard withNearZero opponent .arms other
  let (ready, own) ← placeCard withOther payer .head outsider
  let announced ← runActions ready [⟨.player payer, .playCard source⟩]
  let layer ← (announced.zone .stack).head?
  let (chooseHero, targetEvents) ← (step 64 announced ⟨.player payer, .pickObjectTarget head⟩).toOption
  let (chooseFusion, heroEvents) ← (step 64 chooseHero ⟨.player payer, .pickHeroTarget opponent⟩).toOption
  let reveal := choice.cards a b d
  let deciding ← runActions chooseFusion [⟨.player payer, .pickMay !reveal.isEmpty⟩]
  let (paid, events) ← if reveal.isEmpty then some (deciding, []) else do
    let selected ← runActions deciding (reveal.map fun id => ⟨.player payer, .pickShuffleCard (some id)⟩)
    (step 64 selected ⟨.player payer, .pickShuffleCard none⟩).toOption
  let choseEarth := revealTags paid events .earth
  let choseIce := revealTags paid events .ice
  let waiting ← runActions paid [⟨.player payer, .pass⟩]
  let (resolving, startEvents) ← (step 64 waiting ⟨.player opponent, .pass⟩).toOption
  let face := resolving.characteristics head
  let options := permanentDestructionChoices resolving opponent { types := [.equipment], exactDefense := some 0 }
  let accept : Action := ⟨.player opponent, .pickMay true⟩
  let decline : Action := ⟨.player opponent, .pickMay false⟩
  let spends := choseIce && funded && accepts
  let (settled, effectEvents) ← if choseIce then
      (step 64 resolving (if spends then accept else decline)).toOption
    else some (resolving, [])
  let discarded := if choseIce && !spends then
      if options.length > 1 then some arm else options.head?
    else none
  let (finished, finalEvents) ← if choseIce && !spends && options.length > 1 then do
    let .chooseModal controller _ _ _ modes _ :: _ := settled.pending | none
    let pick := modes.findIdx fun
      | .finishDestroyPermanentChoice _ _ selected _ _ _ => selected == arm
      | _ => false
    if controller != payer || modes.length != 2 || pick >= modes.length then none
    else (step 64 settled ⟨.player payer, .pickMode pick⟩).toOption
    else some (settled, [])
  let destroyed := (startEvents ++ effectEvents ++ finalEvents).filterMap fun
    | .destroyed id => some id
    | _ => none
  return targetEvents == [.targetedEquipment layer head] && heroEvents == [.targetedHero layer opponent] &&
    choseEarth == choice.hasFirst && choseIce == choice.hasSecond &&
    (paid.poolOf payer).resources == 1 && face.any (fun c => c.defense == some (if choseEarth then 0 else 1)) &&
    options.length == (if choseEarth then 1 else 0) + (if otherZero then 1 else 0) &&
    !options.contains own && (legalActions resolving).contains decline == choseIce &&
    (legalActions resolving).contains accept == (choseIce && funded) &&
    destroyed == discarded.toList && (finished.locate head).isNone == (discarded == some head) &&
    (finished.locate arm).isNone == (discarded == some arm) && finished.locate own == some (.player payer .head) &&
    (finished.poolOf opponent).resources == (if funded && !spends then 2 else 0) &&
    (finished.zone .stack).isEmpty && (finished.zone (.player payer .graveyard)).length == 1

#guard [.decline, .first, .second, .separate, .dual].all fun choice =>
  [true, false].all fun funded => [true, false].all fun accepts => [true, false].all fun zero =>
    exposed choice funded accepts zero == some true

end FabTest.EleDualFusionSimulations

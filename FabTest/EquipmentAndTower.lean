module

import FabCards.HVY
import FabCards.OUT
import FabTest.CruSimulationFixtures
meta import FabCards.HVY
meta import FabCards.OUT
meta import FabTest.CruSimulationFixtures

namespace FabTest.EquipmentAndTower

open Fab FabCards FabTest.CruSimulationFixtures

private def board (cards : List CardDef) : GameState :=
  let initial : GameState :=
    { config := .ccDuel, cards := ⟨cards⟩, active := some payer, turn := 4,
      turnOrder := [payer, opponent], phase := .actionPhase, pending := [.priority payer 0] }
  ((initial.setLife payer 40).setLife opponent 40).setPool payer { actionPoints := 1, resources := 5 }

private def attack (power : Int) (weapon : Bool := false) : CardDef :=
  { id := ⟨"equipment-tower-fixture-attack"⟩
    front :=
      { name := "Fixture attack", types := if weapon then [.weapon] else [.action],
        subtypes := if weapon then [.sword, .oneHanded] else [.attack], power := some power,
        cost := some { actionPoints := 1 }, abilities := if weapon then [WTR.weaponAttackAbility 0] else [] } }

private def aura (token ward : Bool) : CardDef :=
  let name := "Fixture aura " ++ toString token ++ " " ++ toString ward
  { id := ⟨name⟩
    front := { name, types := if token then [.token] else [.action], subtypes := [.aura],
               keywords := if ward then [.ward 1] else [] } }

private def play (id : ObjId) : Action := ⟨.player payer, .playCard id⟩
private def defend (choice : ActionKind) : Action := ⟨.player opponent, choice⟩

private def boostNext (s : GameState) (source : ObjId) (amount : Int) : Option GameState :=
  let work := Frame.run payer source false [] [.grant (.nextAttack .any) (.addPower (.const amount)) .thisTurn]
  (advance 64 { s with pending := work :: s.pending } []).toOption.map Prod.fst

private def sandals (base : Int) (weapon : Bool) : Option Bool := do
  let gear := OUT.OUT_182
  let card := attack base weapon
  let (s, id) ← placeCard (board [gear, card]) payer (if weapon then .weapon else .hand) card
  let (s, equipment) ← placeCard s payer .legs gear
  let s ← boostNext s equipment 3
  let action := if weapon then ⟨.player payer, .attackWeapon id⟩ else play id
  let reaction ← runActions s (action :: passBoth ++ passBoth ++ [defend .defendDone] ++ passBoth)
  let active ← reaction.combat.bind CombatChain.activeLink?
  let source ← active.attack
  let activate : Action := ⟨.player payer, .activateAbility equipment 0 (some source)⟩
  if base > 1 then return !(legalActions reaction).contains activate
  let granted ← runActions reaction (activate :: passBoth)
  let link ← granted.combat.bind CombatChain.activeLink?
  return gear.wfBool && linkAttackPower granted link > 1 &&
    linkHasKeyword granted link .goAgain && (granted.locate equipment).isNone

#guard [0, 1, 2].all fun power => [true, false].all fun weapon => sandals power weapon == some true

private def wall (might : Bool) (accept : Bool) : Option Bool := do
  let blocker := HVY.HVY_142_R
  let card := attack 5
  let other := aura false false
  let powerToken := TCC.TCC_105
  let (s, id) ← placeInHand (board [blocker, card, other, powerToken]) payer card
  let (s, block) ← placeInHand s opponent blocker
  let (s, target) ← placeCard s opponent .graveyard card
  let (s, wrong) ← placeCard s opponent .graveyard other
  let s := createTokens s (if might then opponent else payer) powerToken.id 1
  let choice ← runActions s (play id :: passBoth ++ passBoth ++ [defend (.defendCard block), defend .defendDone])
  let resolved ← resolveSingleTrigger choice
  let pick (id : Option ObjId) := defend (.pickShuffleCard id)
  if !might then return !(legalActions resolved).contains (pick (some target))
  let correctChoices := (legalActions resolved).contains (pick (some target)) &&
    !(legalActions resolved).contains (pick (some wrong))
  let done ← runActions resolved ((if accept then [pick (some target)] else []) ++ [pick none])
  return blocker.wfBool && correctChoices &&
    (((done.zone (.player opponent .deck)).head?.bind done.cardDefOf?).map (·.id)) ==
      (if accept then some card.id else none)

#guard [true, false].all fun might => [true, false].all fun accept => wall might accept == some true

private def kimono (token ward : Bool) : Option Bool := do
  let card := DYN.DYN_213
  let target := aura token ward
  let (s, equipment) ← placeCard (board [card, target]) payer .chest card
  let s := s.setPool payer {}
  let (prepared, id) ← if token then
      addObject s (.player payer .permanent)
        { kind := .token target.id, owner := payer, controller := payer, timestamp := ⟨0⟩ }
    else placeCard s payer .permanent target
  let destroy (s : GameState) (id : ObjId) : Option GameState :=
    let work := Frame.run payer equipment false [] [.prim (.destroy (.declared id))]
    (advance 64 { s with pending := work :: .flushTriggers :: s.pending } []).toOption.map Prod.fst
  let first ← destroy prepared id
  let qualifies := !token && ward
  let settled ← if qualifies then resolveSingleTrigger first else some first
  let second ← destroy settled equipment
  let done ← if qualifies then some second else resolveSingleTrigger second
  return card.wfBool && first.pendingTriggers.length == (if qualifies then 1 else 0) &&
    second.pendingTriggers.length == (if qualifies then 0 else 1) &&
    (done.poolOf payer).resources == 1 && (done.locate equipment).isNone

#guard [true, false].all fun token => [true, false].all fun ward => kimono token ward == some true

private def smack (bonus : Int) : Option Bool := do
  let card := TCC.TCC_036_R
  let token := aura true false
  let real := aura false false
  let (s, id) ← placeInHand (board [card, token, real]) payer card
  let (s, permanent) ← placeCard s opponent .permanent real
  let s := createTokens (createTokens s payer token.id 1) opponent token.id 2
  let s ← boostNext s id bonus
  let damage ← runActions s (play id :: passBoth ++ passBoth ++
    [defend .defendDone] ++ passBoth ++ passBoth)
  let tall := bonus ≥ 4
  let done ← if tall then resolveSingleTrigger damage else some damage
  return card.wfBool && damage.pendingTriggers.length == (if tall then 1 else 0) &&
    controlledPermanentCount done payer token.id == 1 &&
    controlledPermanentCount done opponent token.id == (if tall then 0 else 2) &&
    done.locate permanent == some (.player opponent .permanent)

#guard [3, 4].all fun bonus => smack bonus == some true

end FabTest.EquipmentAndTower

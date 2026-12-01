module

import FabCards.MPA
import FabCards.MON
import FabCards.OUT
import FabTest.CruSimulationFixtures
meta import FabCards.MPA
meta import FabCards.MON
meta import FabCards.OUT
meta import FabTest.CruSimulationFixtures

namespace FabTest.AssassinPackEquipmentSimulations

open Fab FabTest.CruSimulationFixtures

private def shield := FabCards.MON.MON_104
private def silver := FabCards.EVR.EVR_195
private def defender := FabCards.WTR.WTR_215_R
private def basic := FabCards.WTR.WTR_203_R
private def dagger := FabCards.WTR.WTR_078

private def assassin : CardDef :=
  { basic with
    id := ⟨"assassin-equipment-attack-fixture"⟩
    front := { basic.front with supertypes := [.class_ .assassin] } }

private def diseaseCards :=
  [FabCards.OUT.OUT_234, FabCards.OUT.OUT_235, FabCards.OUT.OUT_236]

private def board (cards : List CardDef) : GameState :=
  let s : GameState :=
    { config := .ccDuel, cards := ⟨cards⟩, turn := 4, active := some payer
      turnOrder := [payer, opponent], phase := .actionPhase, pending := [.priority payer 0] }
  ((s.setLife payer 24).setLife opponent 24).setPool payer { resources := 10, actionPoints := 1 }

private def play (p : PlayerId) (id : ObjId) : Action := ⟨.player p, .playCard id⟩

private def payBurden (card : CardDef) (auraAvailable : Bool) : Option Bool := do
  let (ready, id) ← placeInHand (board [card, shield, silver]) payer card
  let withTokens := createTokens (createTokens ready opponent shield.id 1) payer silver.id 1
  let tokens := if auraAvailable then createTokens withTokens payer shield.id 2 else withTokens
  let entered ← runActions tokens (play payer id :: passBoth)
  let link ← entered.combat.bind CombatChain.activeLink?
  let source ← link.attack
  let activate : Action := ⟨.player payer, .activateAbility source 0⟩
  if !auraAvailable then return !(legalActions entered).contains activate
  let token ← (entered.zone (.player payer .permanent)).find? (fun id =>
    (entered.cardDefOf? id).any (·.id == shield.id))
  let done ← runActions entered ([activate, ⟨.player payer, .pickObjectTarget token⟩] ++ passBoth)
  let next ← done.combat.bind CombatChain.activeLink?
  return controlledPermanentCount done payer shield.id == 1 &&
    controlledPermanentCount done payer silver.id == 1 &&
    controlledPermanentCount done opponent shield.id == 1 &&
    linkAttackPower done next == linkAttackPower entered link + 1 &&
    !(legalActions done).contains activate

#guard [FabCards.MPA.MPA_147_R, FabCards.MPA.MPA_148_Y, FabCards.MPA.MPA_149_B].all fun card =>
  payBurden card true == some true && payBurden card false == some true

private def equip (s : GameState) (card : CardDef) : Option (GameState × ObjId) := do
  let slot ← card.equipSlot?
  let .player _ kind := equipSlotZone payer slot | none
  placeCard s payer kind card

private def openReaction (s : GameState) (announce : Action) (block : Option ObjId := none) :
    Option GameState :=
  runActions s ([announce] ++ passBoth ++ passBoth ++
    (block.map (fun id => (⟨.player opponent, .defendCard id⟩ : Action))).toList ++
    [⟨.player opponent, .defendDone⟩] ++ passBoth)

private def stepOvers (paidDefense : Bool) : Option Bool := do
  let boots := FabCards.MPA.MPA_012
  let (s, equipment) ← equip (board [assassin, boots, defender]) boots
  let (s, id) ← placeInHand s payer assassin
  let (s, block) ← placeInHand s opponent defender
  let reacting ← openReaction s (play payer id)
  let waiting ← if paidDefense then
    runActions reacting [⟨.player payer, .pass⟩, play opponent block,
      ⟨.player opponent, .pass⟩, ⟨.player payer, .pass⟩]
    else some reacting
  let link ← waiting.combat.bind CombatChain.activeLink?
  let target ← link.attack
  let activate : Action := ⟨.player payer, .activateAbility equipment 1 (some target)⟩
  if !paidDefense then return !(legalActions waiting).contains activate
  let settled ← runActions waiting (activate :: passBoth)
  let after ← settled.combat.bind CombatChain.activeLink?
  return linkHasKeyword settled after .goAgain && (settled.obj? equipment).isNone

#guard stepOvers false == some true
#guard stepOvers true == some true

private def cadaver (infected : Bool) : Option Bool := do
  let armor := FabCards.MPA.MPA_007
  let disease := FabCards.OUT.OUT_234
  let (s, equipment) ← equip (board [assassin, armor, basic, disease]) armor
  let (s, attack) ← placeInHand s payer assassin
  let (s, block) ← placeInHand s opponent basic
  let ready := if infected then createTokens s opponent disease.id 1 else s
  let reacting ← openReaction ready (play payer attack) (some block)
  let link ← reacting.combat.bind CombatChain.activeLink?
  let target ← link.attack
  let ability : Action := ⟨.player payer, .activateAbility equipment 1 (some target)⟩
  if !infected then return !(legalActions reacting).contains ability
  let adjusted ← runActions reacting (ability :: passBoth)
  let after ← adjusted.combat.bind CombatChain.activeLink?
  return linkTotalDefense adjusted after + 1 == linkTotalDefense reacting link &&
    (adjusted.obj? equipment).isNone

#guard cadaver false == some true
#guard cadaver true == some true

private def stackTrigger (s : GameState) : Option GameState := do
  let [trigger] := s.pendingTriggers | none
  runActions s ([⟨.player payer, .pickTriggerStart payer⟩,
    ⟨.player payer, .pickTrigger trigger.id⟩] ++ passBoth)

private def phial : Option Bool := do
  let card := FabCards.MPA.MPA_006
  let (s, equipment) ← placeCard (board (dagger :: card :: diseaseCards)) payer .weapon card
  let (s, source) ← placeCard s payer .weapon dagger
  let reacting ← openReaction s ⟨.player payer, .attackWeapon source⟩
  let ability : Action := ⟨.player payer, .activateAbility equipment 1 (some source)⟩
  let granted ← runActions reacting (ability :: passBoth)
  let damaged ← runActions granted passBoth
  let target ← stackTrigger damaged
  let infected ← runActions target [⟨.player payer, .pickMode 0⟩]
  return (infected.obj? equipment).isNone &&
    (diseaseCards.map (fun d => controlledPermanentCount infected opponent d.id)).sum == 1 &&
    (diseaseCards.map (fun d => controlledPermanentCount infected payer d.id)).sum == 0

#guard phial == some true

private def recovery (weapons : List CardDef) (available : Bool) : Option Bool := do
  let phial := FabCards.MPA.MPA_006
  let s := board (phial :: silver :: weapons)
  let (s, old) ← placeCard s payer .graveyard phial
  let s ← weapons.foldlM (fun current weapon => (placeCard current payer .weapon weapon).map Prod.fst) s
  let s := createTokens s payer silver.id 2
  let s := { s with phase := .startPhase, pending := [.startPhaseWork payer, .actionPhaseStart payer] }
  let (waiting, _) ← (advance 64 s []).toOption
  let [trigger] := waiting.pendingTriggers | none
  let ready ← runActions waiting [
    ⟨.player payer, .pickTriggerStart payer⟩, ⟨.player payer, .pickTrigger trigger.id⟩,
    ⟨.player payer, .pickMode 1⟩]
  let equipped := (ready.zone (.player payer .weapon)).any (fun id =>
    (ready.cardDefOf? id).any (·.id == phial.id))
  return equipped == available && (ready.locate old).isSome == !available &&
    controlledPermanentCount ready payer silver.id == 0

#guard recovery [dagger] true == some true
#guard recovery [dagger, dagger] false == some true
#guard recovery [FabCards.WTR.WTR_003] false == some true

private def hitPayoff (reaction : CardDef) (tokens : List CardId) (goAgain : Bool) : Option Bool := do
  let (s, source) ← placeInHand (board (assassin :: reaction :: diseaseCards)) payer assassin
  let (s, card) ← placeInHand s payer reaction
  let window ← openReaction s (play payer source)
  let granted ← runActions window (play payer card :: passBoth)
  let link ← granted.combat.bind CombatChain.activeLink?
  let damaged ← runActions granted passBoth
  let resolved ← stackTrigger damaged
  return linkHasKeyword granted link .goAgain == goAgain &&
    diseaseCards.all (fun d =>
      controlledPermanentCount resolved opponent d.id == if tokens.contains d.id then 1 else 0)

#guard hitPayoff FabCards.MPA.MPA_031_B (diseaseCards.map (·.id)) false == some true
#guard hitPayoff FabCards.MPA.MPA_118_Y [FabCards.OUT.OUT_236.id] true == some true
#guard hitPayoff FabCards.MPA.MPA_119_Y [FabCards.OUT.OUT_234.id] true == some true
#guard hitPayoff FabCards.MPA.MPA_120_Y [FabCards.OUT.OUT_235.id] true == some true

end FabTest.AssassinPackEquipmentSimulations

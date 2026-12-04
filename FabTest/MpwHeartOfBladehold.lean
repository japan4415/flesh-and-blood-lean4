module

import FabCards.MPW
import FabTest.CruSimulationFixtures
meta import FabCards.MPW
meta import FabTest.CruSimulationFixtures

namespace FabTest.MpwHeartOfBladehold

open Fab FabCards FabTest.CruSimulationFixtures

private def armor := MPW.MPW_018
private def weapon (subtype : Subtype) : CardDef := {
  id := ⟨if subtype == .sword then "Bladehold Sword" else "Bladehold Axe"⟩, front := {
    name := "Fixture Weapon", types := [.weapon], subtypes := [subtype, .oneHanded],
    power := some 3, abilities := [WTR.weaponAttackAbility 2] } }
private def board : GameState :=
  let s : GameState := {
    config := .ccDuel, cards := ⟨[armor, weapon .sword, weapon .axe]⟩
    active := some payer, turn := 4, phase := .actionPhase, turnOrder := [payer, opponent],
    pending := [.priority payer 0] }
  ((s.setLife payer 30).setLife opponent 30).setPool payer { actionPoints := 1, resources := 3 }

private def act (kind : ActionKind) : Action := ⟨.player payer, kind⟩

private def grantWaiver (earlierSwords : Nat) (subtype : Subtype) : Option (GameState × ObjId) := do
  let history := [(opponent, [.sword]), (payer, [.axe])] ++ List.replicate earlierSwords (payer, [.sword])
  let (s, equipment) ← placeCard { board with weaponAttacksThisTurn := history } payer .chest armor
  let (s, sword) ← placeCard s payer .weapon (weapon subtype)
  let ready ← runActions s (act (.activateAbility equipment 0) :: passBoth)
  if !(ready.locate equipment).isNone || (ready.poolOf payer).actionPoints != 1 then none
  else some (ready, sword)

private def offers (earlierSwords : Nat) (subtype : Subtype) : Option Bool := do
  let (s, sword) ← grantWaiver earlierSwords subtype
  let next ← runActions s [act (.attackWeapon sword)]
  return match next.pending with
  | .chooseOptionalPlayCost _ _ _ _ _ (.waiveWeaponBaseResources ..) :: _ => true
  | _ => false

private def pays (useWaiver : Bool) : Option Bool := do
  let (s, sword) ← grantWaiver 1 .sword
  let surcharge : ContinuousEffect := {
    id := s.nextTimestamp, controller := opponent, source := ⟨999⟩, target := .player payer
    op := .addCostRes 1, timestamp := ⟨s.nextTimestamp⟩ }
  let before := { s with activeEffects := s.activeEffects ++ [surcharge] }
  let paid ← runActions before [act (.attackWeapon sword), act (.pickMay useWaiver)]
  return armor.wfBool && (paid.poolOf payer).resources == (if useWaiver then 2 else 0) &&
    (paid.poolOf payer).actionPoints == 0 && (paid.zone .stack).length == 1

#guard offers 0 .sword == some false
#guard offers 1 .sword == some true
#guard offers 1 .axe == some false
#guard offers 2 .sword == some false
#guard pays true == some true
#guard pays false == some true

end FabTest.MpwHeartOfBladehold

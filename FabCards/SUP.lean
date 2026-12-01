module

public import FabCards.SUP.Meta
public import FabCards.TCC
public import FabCards.WTR

@[expose] public section

namespace FabCards.SUP

open Fab FabCards.SUP.Meta

/-- Cruel Ambition creates three Might tokens and has Go Again. -/
def SUP_118_R : CardDef := { WTR.draftCard SUP_118_R_meta [] (some {
  body := .prim (.createToken .controller TCC.TCC_105.id 3) }) with status := .full }

/-- Power Play, red. -/
def SUP_186_R : CardDef :=
  { WTR.arsenalAttackPower SUP_186_R_meta 5 with status := .full }

/-- Power Play, yellow. -/
def SUP_187_Y : CardDef :=
  { WTR.arsenalAttackPower SUP_187_Y_meta 5 with status := .full }

/-- Power Play, blue. -/
def SUP_188_B : CardDef :=
  { WTR.arsenalAttackPower SUP_188_B_meta 5 with status := .full }

/-- Asking for Trouble gives the attacking hero a Vigor token when it defends. -/
def SUP_140_Y : CardDef :=
  { WTR.draftCard SUP_140_Y_meta [.triggered .onDefend false none none {
    body := .prim (.createToken .attackingHero TCC.TCC_107.id 1) }]
    with status := .full }

/-- Create a Vigor if a six-power card is in the controller's pitch zone. -/
def highPitchedHowl (base : CardDef) : CardDef :=
  let pitched := Condition.zoneCountGe .controller .pitch WTR.power6Filter 1
  WTR.draftCard base [.triggered .onAttack false none (some pitched) {
    body := .ifThen pitched (.prim (.createToken .controller TCC.TCC_107.id 1)) .nop }]

/-- High Pitched Howl, red. -/
def SUP_155_R : CardDef := { highPitchedHowl SUP_155_R_meta with status := .full }

/-- High Pitched Howl, yellow. -/
def SUP_156_Y : CardDef := { highPitchedHowl SUP_156_Y_meta with status := .full }

/-- High Pitched Howl, blue. -/
def SUP_157_B : CardDef := { highPitchedHowl SUP_157_B_meta with status := .full }

/-- Garland of Spring turns the spent equipment into one resource. -/
def SUP_212 : CardDef := { WTR.draftCard SUP_212_meta [
    .activated .action false { actionPoints := 1 } [{ cost := .destroySelf }] none true {
      body := .prim (.gainResource .controller (.const 1)) }]
  with status := .full }

/-- Punching Gloves improves the next attack action card the controller plays this turn. -/
def SUP_213 : CardDef := { WTR.draftCard SUP_213_meta [
    .activated .action false { actionPoints := 1, resources := 2 } [{ cost := .destroySelf }] none true {
      body := .grant (.nextCardPlayed .attackAction) (.addPower (.const 2)) .thisTurn }]
  with status := .full }

/-- Intimidate the hero who is defending the attack. -/
def instillFear (base : CardDef) : CardDef :=
  WTR.draftCard base [.triggered .onAttack false none none {
    body := .prim (.intimidate .defendingHero) }]

/-- Instill Fear, red. -/
def SUP_107_R : CardDef :=
  { instillFear SUP_107_R_meta with status := .full }

/-- Instill Fear, yellow. -/
def SUP_108_Y : CardDef :=
  { instillFear SUP_108_Y_meta with status := .full }

/-- Instill Fear, blue. -/
def SUP_109_B : CardDef :=
  { instillFear SUP_109_B_meta with status := .full }

/-- Counter used by the three abilities that make up Suspense (CR 8.3.42). -/
def suspenseCounter : CounterKind := .named "suspense"

/-- Give a Suspense aura its entry counters, upkeep trigger, and empty-counter trigger. -/
def suspenseAura (base : CardDef) (abilities : List Ability) : CardDef :=
  let suspend := WTR.draftCard base ([
    .triggered .onStartOfTurn false none none {
      body := .prim (.removeCounter .self_ suspenseCounter (.const 1)) },
    .triggered (.onCountersEmptied suspenseCounter) false none none {
      body := .prim (.destroy .self_) }] ++ abilities)
  { suspend with front := { suspend.front with entryCounters := [(suspenseCounter, 2)] } }

/-- Give the controller a power bonus for their next attack after the aura leaves. -/
def suspensePower (base : CardDef) (bonus : Nat) : CardDef :=
  suspenseAura base [.triggered .onLeaveArena false none none {
    body := .grant (.nextAttack .any) (.addPower (.const bonus)) .thisTurn }]

/-- Leave Them Hanging can intimidate any hero on entry and grants power when it leaves. -/
def SUP_074_R : CardDef :=
  { suspenseAura SUP_074_R_meta [
      .triggered .onEnterArena false none none {
        targets := [{ kind := .hero }], body := .prim (.intimidate (.ownerOfSlot 0)) },
      .triggered .onLeaveArena false none none {
        body := .grant (.nextAttack .any) (.addPower (.const 4)) .thisTurn }] with status := .full }

/-- In the Palm of Your Hand draws separately on entry and departure. -/
def SUP_171_R : CardDef :=
  let draw : EffectDef := { body := .prim (.draw .controller (.const 1)) }
  { suspenseAura SUP_171_R_meta [.triggered .onEnterArena false none none draw,
    .triggered .onLeaveArena false none none draw] with status := .full }

/-- Hungry for More grants life when the aura leaves. -/
def SUP_175_R : CardDef :=
  { suspenseAura SUP_175_R_meta [.triggered .onLeaveArena false none none {
      body := .prim (.gainLife .controller (.const 3)) }] with status := .full }

/-- Act of Glory, red. -/
def SUP_195_R : CardDef := { suspensePower SUP_195_R_meta 6 with status := .full }

/-- Act of Glory, yellow. -/
def SUP_196_Y : CardDef := { suspensePower SUP_196_Y_meta 5 with status := .full }

/-- Act of Glory, blue. -/
def SUP_197_B : CardDef := { suspensePower SUP_197_B_meta 4 with status := .full }

/-- Edge of Their Seats, red. -/
def SUP_201_R : CardDef := { suspensePower SUP_201_R_meta 5 with status := .full }

/-- Edge of Their Seats, yellow. -/
def SUP_202_Y : CardDef := { suspensePower SUP_202_Y_meta 4 with status := .full }

/-- Edge of Their Seats, blue. -/
def SUP_203_B : CardDef := { suspensePower SUP_203_B_meta 3 with status := .full }

/-- Tension in the Air, red. -/
def SUP_204_R : CardDef := { suspensePower SUP_204_R_meta 4 with status := .full }

/-- Tension in the Air, yellow. -/
def SUP_205_Y : CardDef := { suspensePower SUP_205_Y_meta 3 with status := .full }

/-- Tension in the Air, blue. -/
def SUP_206_B : CardDef := { suspensePower SUP_206_B_meta 2 with status := .full }

/-- Strengthen the next attack and create a Might token. -/
def SUP_119_R : CardDef :=
  { WTR.draftCard SUP_119_R_meta [] (some { body := .seqL [
    .grant (.nextAttack .any) (.addPower (.const 3)) .thisTurn,
    .prim (.createToken .controller TCC.TCC_105.id 1) ] }) with status := .full }

/-- Strengthen the next attack and create Vigor if a six-power card is in pitch. -/
def SUP_138_R : CardDef :=
  { WTR.draftCard SUP_138_R_meta [] (some { body := .seqL [
    .grant (.nextAttack .any) (.addPower (.const 3)) .thisTurn,
    .ifThen (.zoneCountGe .controller .pitch WTR.power6Filter 1)
      (.prim (.createToken .controller TCC.TCC_107.id 1)) .nop ] }) with status := .full }

/-- Toughness expires on an opponent's turn and strengthens the next defending action card. -/
def SUP_241 : CardDef :=
  { WTR.draftCard SUP_241_meta [.triggered .onOpponentStartOfTurn false none none { body := .seqL [
    .prim (.destroy .self_),
    .grant (.nextDefend { types := [.action] }) (.addDefense (.const 1)) .thisTurn ] }] with status := .full }

/-- Humble Entrance creates three Toughness tokens. -/
def SUP_060_B : CardDef :=
  { WTR.draftCard SUP_060_B_meta [] (some {
    body := .prim (.createToken .controller SUP_241.id 3) }) with status := .full }

/-- Confidence expires at its controller's turn and limits non-Block defenses for one attack. -/
def SUP_239 : CardDef :=
  { WTR.draftCard SUP_239_meta [.triggered .onStartOfTurn false none none {
    body := .seqL [.prim (.destroy .self_), .grant (.nextCardPlayed .attackAction)
      (.nonBlockDefenseLimit 2) .thisTurn] }] with status := .full }

/-- Require a controlled face-up permanent with Suspense. -/
def hasSuspense : Condition :=
  .controlledPermanentCountGe { subtypes := [.aura], keywords := [.suspense] } 1

/-- Trade the equipment for a Confidence token while a Suspense Aura is present. -/
def SUP_169 : CardDef :=
  { WTR.draftCard SUP_169_meta [.activated .action false { actionPoints := 1, resources := 3 }
    [{ cost := .destroySelf }] (some hasSuspense) true {
    body := .prim (.createToken .controller SUP_239.id 1) }] with status := .full }

/-- Gain a Confidence token after attacking or defending with a controlled Suspense Aura. -/
def fullOfBravado (base : CardDef) : CardDef :=
  let reward := Effect.prim (.createToken .controller SUP_239.id 1)
  WTR.draftCard base [
    .triggered .onAttack false none (some hasSuspense) { body := reward },
    .triggered .onDefend false none (some hasSuspense) { body := reward } ]

/-- Full of Bravado, red. -/
def SUP_178_R : CardDef := { fullOfBravado SUP_178_R_meta with status := .full }

/-- Full of Bravado, yellow. -/
def SUP_179_Y : CardDef := { fullOfBravado SUP_179_Y_meta with status := .full }

/-- Full of Bravado, blue. -/
def SUP_180_B : CardDef := { fullOfBravado SUP_180_B_meta with status := .full }

/-- Logical cards introduced with Super Slam. -/
def supCards : List CardDef :=
  let overrides := [
  SUP_169, SUP_178_R, SUP_179_Y, SUP_180_B, SUP_239,
    SUP_060_B, SUP_241,
    SUP_119_R, SUP_138_R,
    SUP_074_R, SUP_171_R, SUP_175_R, SUP_195_R, SUP_196_Y, SUP_197_B,
    SUP_201_R, SUP_202_Y, SUP_203_B, SUP_204_R, SUP_205_Y, SUP_206_B,
    SUP_107_R, SUP_108_Y, SUP_109_B,
    SUP_155_R, SUP_156_Y, SUP_157_B, SUP_212, SUP_213, SUP_118_R, SUP_140_Y, SUP_186_R, SUP_187_Y, SUP_188_B]
  Meta.allMeta.map fun base => (overrides.find? (fun card => card.id == base.id)).getD base

end FabCards.SUP

end

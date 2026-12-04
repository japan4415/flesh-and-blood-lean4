module

public import FabCards.SUP.Meta
public import FabCards.ROS
public import FabCards.DTD
public import FabCards.EVR
public import FabCards.HVY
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

/-- A live six-power card in the controller's current pitch zone. -/
def sixPowerInPitch : Condition := .zoneCountGe .controller .pitch WTR.power6Filter 1

/-- Tap to prepare the next attack while the pitch condition is true. -/
def SUP_125 : CardDef := { WTR.draftCard SUP_125_meta [
    .activated .action false { actionPoints := 1, resources := 1 } [{ cost := .tapSource }]
      (some sixPowerInPitch) true { body := .grant (.nextAttack .any) (.addPower (.const 1)) .thisTurn } ]
  with status := .full }

/-- Destroy the equipment to create three Vigor tokens while its pitch condition is true. -/
def SUP_126 : CardDef := { WTR.draftCard SUP_126_meta [
    .activated .action false { actionPoints := 1, resources := 3 } [{ cost := .destroySelf }]
      (some sixPowerInPitch) true { body := .prim (.createToken .controller TCC.TCC_107.id 3) } ]
  with status := .full }

/-- Buckwild reads the pitch condition until the attack resolves. -/
def buckwild (base : CardDef) : CardDef :=
  WTR.draftCard base [.static_ (some sixPowerInPitch) .self_ (.grantKeyword .goAgain)]

/-- Rough Up's power changes as the controller's pitch zone changes. -/
def roughUp (base : CardDef) : CardDef :=
  WTR.draftCard base [.static_ (some sixPowerInPitch) .self_ (.addPower (.const 1))]

/-- Buckwild, red. -/
def SUP_143_R : CardDef := { buckwild SUP_143_R_meta with status := .full }

/-- Buckwild, yellow. -/
def SUP_144_Y : CardDef := { buckwild SUP_144_Y_meta with status := .full }

/-- Buckwild, blue. -/
def SUP_145_B : CardDef := { buckwild SUP_145_B_meta with status := .full }

/-- Rough Up, red. -/
def SUP_158_R : CardDef := { roughUp SUP_158_R_meta with status := .full }

/-- Rough Up, yellow. -/
def SUP_159_Y : CardDef := { roughUp SUP_159_Y_meta with status := .full }

/-- Rough Up, blue. -/
def SUP_160_B : CardDef := { roughUp SUP_160_B_meta with status := .full }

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

/-- Strongest Survive offers the hit hero a reveal based on actual damage dealt. -/
def strongestSurvive (card : CardDef) : CardDef :=
  WTR.draftCard card [.triggered .onHitHero false none none {
    body := .prim (.attackHitReward .discardUnlessRevealStronger) }]

/-- Strongest Survive, red. -/
def SUP_135_R : CardDef := { strongestSurvive SUP_135_R_meta with status := .full }

/-- Strongest Survive, yellow. -/
def SUP_136_Y : CardDef := { strongestSurvive SUP_136_Y_meta with status := .full }

/-- Strongest Survive, blue. -/
def SUP_137_B : CardDef := { strongestSurvive SUP_137_B_meta with status := .full }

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

/-- The attack loses power if its controller declines or cannot pay one resource. -/
def blusterAttack (base : CardDef) : CardDef :=
  WTR.draftCard base [.triggered .onAttack false none none {
    body := .unlessPayResources .controller 1 (.grant .self_ (.addPower (.const (-1))) .thisChainLink) }]

/-- Bluster Buff. -/
def SUP_221_R : CardDef := { blusterAttack SUP_221_R_meta with status := .full }

/-- Chest Puff. -/
def SUP_222_R : CardDef := { blusterAttack SUP_222_R_meta with status := .full }

/-- Look Tuff. -/
def SUP_223_R : CardDef := { blusterAttack SUP_223_R_meta with status := .full }

/-- Strengthen the attack only after the controller successfully pays its resolving cost. -/
def punchAbove (base : CardDef) (power : Nat) : CardDef :=
  WTR.draftCard base [.triggered .onAttack false none none {
    body := .mayPayResources .controller 3 (.grant .self_ (.addPower (.const power)) .thisChainLink) }]

/-- Punch Above Your Weight, red. -/
def SUP_224_R : CardDef := { punchAbove SUP_224_R_meta 5 with status := .full }

/-- Punch Above Your Weight, yellow. -/
def SUP_225_Y : CardDef := { punchAbove SUP_225_Y_meta 4 with status := .full }

/-- Punch Above Your Weight, blue. -/
def SUP_226_B : CardDef := { punchAbove SUP_226_B_meta 3 with status := .full }

/-- Choose up to three resources and create a token for each resource actually paid. -/
def resolvingTokenPayment (base : CardDef) (trigger : Trigger) (token : CardId) : CardDef :=
  let amounts : List Effect := (List.range 3).map fun index =>
    .mayPayResources .controller (index + 1) (.prim (.createToken .controller token (index + 1)))
  WTR.draftCard base [.triggered trigger false none none { body := .chooseOneL (.nop :: amounts) }]

/-- Dig In, red. -/
def SUP_036_R : CardDef := { resolvingTokenPayment SUP_036_R_meta .onDefend SUP_241.id with status := .full }

/-- Dig In, yellow. -/
def SUP_037_Y : CardDef := { resolvingTokenPayment SUP_037_Y_meta .onDefend SUP_241.id with status := .full }

/-- Dig In, blue. -/
def SUP_038_B : CardDef := { resolvingTokenPayment SUP_038_B_meta .onDefend SUP_241.id with status := .full }

/-- Bask in Your Own Greatness, red. -/
def SUP_098_R : CardDef := { resolvingTokenPayment SUP_098_R_meta .onAttack TCC.TCC_105.id with status := .full }

/-- Bask in Your Own Greatness, yellow. -/
def SUP_099_Y : CardDef := { resolvingTokenPayment SUP_099_Y_meta .onAttack TCC.TCC_105.id with status := .full }

/-- Bask in Your Own Greatness, blue. -/
def SUP_100_B : CardDef := { resolvingTokenPayment SUP_100_B_meta .onAttack TCC.TCC_105.id with status := .full }

/-- Grant a bonus to the next attack and record the controller's crowd response. -/
def crowdPose (base : CardDef) (power : Nat) (response : CrowdResponse) : CardDef :=
  WTR.draftCard base [] (some { body := .seqL [
    .grant (.nextAttack .any) (.addPower (.const power)) .thisTurn,
    .prim (.crowdRespond (.player .controller) response) ] })

/-- React when the controller is ahead of or behind every other hero. -/
def crowdAttackOrDefense (base : CardDef) (ordering : Ordering) (response : CrowdResponse) : CardDef :=
  let condition := Condition.compareLifeToOtherHeroes ordering
  let effect : EffectDef := { body := .prim (.crowdRespond (.player .controller) response) }
  WTR.draftCard base [.triggered .onAttack false none (some condition) effect,
    .triggered .onDefend false none (some condition) effect]

/-- Reward targeting a hero of the indicated talent and respond to a subsequent hit. -/
def crowdAgainstTalent (base : CardDef) (talent : Talent) (power : Nat) (response : CrowdResponse) : CardDef :=
  let condition := Condition.activeDefenderSupertype (.talent talent)
  WTR.draftCard base [
    .triggered .onAttackHero false none (some condition) {
      body := .grant .self_ (.addPower (.const power)) .thisChainLink },
    .triggered .onHitHero false none (some condition) {
      body := .prim (.crowdRespond (.player .controller) response) } ]

/-- Strengthen the attack whenever the controller has already received the specified response. -/
def crowdForLifeGap (base : CardDef) (ordering : Ordering) (power : Nat) (response : CrowdResponse) : CardDef :=
  WTR.draftCard base [
    .triggered .onAttackHero false none (some (.compareLifeToDefendingHero ordering)) {
      body := .prim (.crowdRespond (.player .controller) response) },
    .static_ (some (.crowdResponseThisTurn response)) .self_ (.addPower (.const power)) ]

/-- Strengthen the next attack action and send each audience response to matching heroes. -/
def primeCrowd (base : CardDef) (power : Nat) : CardDef :=
  WTR.draftCard base [] (some { body := .seqL [
    .grant (.nextCardPlayed .attackAction) (.addPower (.const power)) .thisTurn,
    .prim (.crowdRespond (.heroesWith (.talent .revered)) .cheer),
    .prim (.crowdRespond (.heroesWith (.talent .reviled)) .boo) ] })

/-- Big Bully compares life when the trigger resolves and doubles base power while attacking. -/
def SUP_067_R : CardDef := { WTR.draftCard SUP_067_R_meta [
  .triggered .onAttackHero false none none {
    body := .ifThen (.compareLifeToHero .defendingHero .gt)
      (.prim (.crowdRespond (.player .controller) .boo)) .nop },
  .static_ (some (.and_ .sourceAttacking (.crowdResponseThisTurn .boo))) .self_ (.multiplyBasePower 2) ]
  with status := .full }

/-- Comeback Kid, red. -/
def SUP_027_R : CardDef := { crowdForLifeGap SUP_027_R_meta .lt 1 .cheer with status := .full }

/-- Comeback Kid, yellow. -/
def SUP_028_Y : CardDef := { crowdForLifeGap SUP_028_Y_meta .lt 1 .cheer with status := .full }

/-- Comeback Kid, blue. -/
def SUP_029_B : CardDef := { crowdForLifeGap SUP_029_B_meta .lt 1 .cheer with status := .full }

/-- Fight from Behind, red. -/
def SUP_040_R : CardDef := { crowdAttackOrDefense SUP_040_R_meta .lt .cheer with status := .full }

/-- Fight from Behind, yellow. -/
def SUP_041_Y : CardDef := { crowdAttackOrDefense SUP_041_Y_meta .lt .cheer with status := .full }

/-- Fight from Behind, blue. -/
def SUP_042_B : CardDef := { crowdAttackOrDefense SUP_042_B_meta .lt .cheer with status := .full }

/-- Turn the Crowd Grateful, red. -/
def SUP_049_R : CardDef := { crowdAgainstTalent SUP_049_R_meta .reviled 1 .cheer with status := .full }

/-- Turn the Crowd Grateful, yellow. -/
def SUP_050_Y : CardDef := { crowdAgainstTalent SUP_050_Y_meta .reviled 1 .cheer with status := .full }

/-- Turn the Crowd Grateful, blue. -/
def SUP_051_B : CardDef := { crowdAgainstTalent SUP_051_B_meta .reviled 1 .cheer with status := .full }

/-- Heroic Pose, red. -/
def SUP_057_R : CardDef := { crowdPose SUP_057_R_meta 3 .cheer with status := .full }

/-- Heroic Pose, yellow. -/
def SUP_058_Y : CardDef := { crowdPose SUP_058_Y_meta 2 .cheer with status := .full }

/-- Heroic Pose, blue. -/
def SUP_059_B : CardDef := { crowdPose SUP_059_B_meta 1 .cheer with status := .full }

/-- Mocking Blow, red. -/
def SUP_090_R : CardDef := { crowdForLifeGap SUP_090_R_meta .gt 4 .boo with status := .full }

/-- Mocking Blow, yellow. -/
def SUP_091_Y : CardDef := { crowdForLifeGap SUP_091_Y_meta .gt 3 .boo with status := .full }

/-- Mocking Blow, blue. -/
def SUP_092_B : CardDef := { crowdForLifeGap SUP_092_B_meta .gt 2 .boo with status := .full }

/-- Clench the Upper Hand, red. -/
def SUP_101_R : CardDef := { crowdAttackOrDefense SUP_101_R_meta .gt .boo with status := .full }

/-- Clench the Upper Hand, yellow. -/
def SUP_102_Y : CardDef := { crowdAttackOrDefense SUP_102_Y_meta .gt .boo with status := .full }

/-- Clench the Upper Hand, blue. -/
def SUP_103_B : CardDef := { crowdAttackOrDefense SUP_103_B_meta .gt .boo with status := .full }

/-- Turn the Crowd Hateful, red. -/
def SUP_114_R : CardDef := { crowdAgainstTalent SUP_114_R_meta .revered 3 .boo with status := .full }

/-- Turn the Crowd Hateful, yellow. -/
def SUP_115_Y : CardDef := { crowdAgainstTalent SUP_115_Y_meta .revered 3 .boo with status := .full }

/-- Turn the Crowd Hateful, blue. -/
def SUP_116_B : CardDef := { crowdAgainstTalent SUP_116_B_meta .revered 3 .boo with status := .full }

/-- Villainous Pose, red. -/
def SUP_120_R : CardDef := { crowdPose SUP_120_R_meta 4 .boo with status := .full }

/-- Villainous Pose, yellow. -/
def SUP_121_Y : CardDef := { crowdPose SUP_121_Y_meta 3 .boo with status := .full }

/-- Villainous Pose, blue. -/
def SUP_122_B : CardDef := { crowdPose SUP_122_B_meta 2 .boo with status := .full }

/-- Prime the Crowd, red. -/
def SUP_236_R : CardDef := { primeCrowd SUP_236_R_meta 4 with status := .full }

/-- Prime the Crowd, yellow. -/
def SUP_237_Y : CardDef := { primeCrowd SUP_237_Y_meta 3 with status := .full }

/-- Prime the Crowd, blue. -/
def SUP_238_B : CardDef := { primeCrowd SUP_238_B_meta 2 with status := .full }

/-- Toby Jugs offers a resource for two defense through the turn. -/
def SUP_214 : CardDef :=
  { WTR.draftCard SUP_214_meta [.triggered .onDefend false none none {
    body := .mayPayResources .controller 1 (.grant .self_ (.addDefense (.const 2)) .thisTurn) }] with status := .full }

/-- A defending piece may remove a Suspense counter from a controlled Aura for a reward. -/
def suspenseDefense (base : CardDef) (reward : CounterRemovalReward) : CardDef :=
  WTR.draftCard base [.triggered .onDefend false none none {
    body := .prim (.choosePermanentCounterRemoval .controller suspenseCounter
      { subtypes := [.aura] } (reward := some reward)) }]

/-- Virtuoso Bodice trades a Suspense counter for two resources. -/
def SUP_273 : CardDef := { suspenseDefense SUP_273_meta (.resources 2) with status := .full }

/-- Attention Grabbers trades a Suspense counter for two additional defense this link. -/
def SUP_274 : CardDef := { suspenseDefense SUP_274_meta (.defenseThisLink 2) with status := .full }

/-- Boots to the Boards pays for up to three Toughness tokens when defending. -/
def SUP_275 : CardDef :=
  { resolvingTokenPayment SUP_275_meta .onDefend SUP_241.id with status := .full }

/-- Two Steps Ahead destroys itself at turn start to create Confidence and Might. -/
def SUP_075_B : CardDef :=
  { WTR.draftCard SUP_075_B_meta [.triggered .onStartOfTurn false none none {
    body := .seqL [.prim (.destroy .self_), .prim (.createToken .controller SUP_239.id 1),
      .prim (.createToken .controller TCC.TCC_105.id 3)] }] with status := .full }

/-- Give this attack's defending hero a token if it never hit that hero. -/
def missToken (base : CardDef) (token : CardId) : CardDef :=
  WTR.draftCard base [.triggered .onChainClose false none none {
    body := .ifThen .missedDefendingHeroOnChain
      (.prim (.createToken .defendingHero token 1)) .nop }]

/-- Who's the Tough Guy?, red. -/
def SUP_052_R : CardDef := { missToken SUP_052_R_meta SUP_241.id with status := .full }

/-- Who's the Tough Guy?, yellow. -/
def SUP_053_Y : CardDef := { missToken SUP_053_Y_meta SUP_241.id with status := .full }

/-- Who's the Tough Guy?, blue. -/
def SUP_054_B : CardDef := { missToken SUP_054_B_meta SUP_241.id with status := .full }

/-- Take That!, red. -/
def SUP_111_R : CardDef := { missToken SUP_111_R_meta TCC.TCC_105.id with status := .full }

/-- Take That!, yellow. -/
def SUP_112_Y : CardDef := { missToken SUP_112_Y_meta TCC.TCC_105.id with status := .full }

/-- Take That!, blue. -/
def SUP_113_B : CardDef := { missToken SUP_113_B_meta TCC.TCC_105.id with status := .full }

/-- Give 'Em a Piece of Your Mind, red. -/
def SUP_152_R : CardDef := { missToken SUP_152_R_meta TCC.TCC_107.id with status := .full }

/-- Give 'Em a Piece of Your Mind, yellow. -/
def SUP_153_Y : CardDef := { missToken SUP_153_Y_meta TCC.TCC_107.id with status := .full }

/-- Give 'Em a Piece of Your Mind, blue. -/
def SUP_154_B : CardDef := { missToken SUP_154_B_meta TCC.TCC_107.id with status := .full }

/-- Shoot Your Mouth Off, red. -/
def SUP_189_R : CardDef := { missToken SUP_189_R_meta SUP_239.id with status := .full }

/-- Shoot Your Mouth Off, yellow. -/
def SUP_190_Y : CardDef := { missToken SUP_190_Y_meta SUP_239.id with status := .full }

/-- Shoot Your Mouth Off, blue. -/
def SUP_191_B : CardDef := { missToken SUP_191_B_meta SUP_239.id with status := .full }

/-- Old Favorite rewards a cheer and returns to deck after defending at six or more. -/
def SUP_023_Y : CardDef :=
  { WTR.draftCard SUP_023_Y_meta [
      .triggered .onAttack false none none {
        body := .ifThen (.crowdResponseThisTurn .cheer)
          (.prim (.createToken .controller SUP_241.id 1)) .nop },
      .triggered .onDefend false none none {
        body := .ifThen (.sourceDefenseAtLeast 6)
          (.onCombatClose (.prim (.moveCard .self_ .deck .bottom true))) .nop } ]
    with status := .full }

/-- Create three copies of a token already controlled when the attack trigger resolves. -/
def escalateToken (base token : CardDef) : CardDef :=
  WTR.draftCard base [.triggered .onAttack false none none {
    body := .ifThen (.controlledPermanentCountGe { nameIn := [token.front.name] } 1)
      (.prim (.createToken .controller token.id 3)) .nop }]

/-- Good Natured Brutality receives defense and a cheer when the hand is empty. -/
def SUP_004_Y : CardDef :=
  { WTR.draftCard SUP_004_Y_meta [.triggered .onDefend false none none {
    body := .ifThen (.not_ (.zoneCountGe .controller .hand .any 1)) (.seqL [
      .grant .self_ (.addDefense (.const 6)) .thisChainLink,
      .prim (.crowdRespond (.player .controller) .cheer) ]) .nop }] with status := .full }

/-- Escalate Order creates three Toughness tokens if its controller has one. -/
def SUP_022_R : CardDef :=
  { escalateToken SUP_022_R_meta SUP_241 with status := .full }

/-- Escalate Violence creates three Might tokens if its controller has one. -/
def SUP_084_B : CardDef :=
  { escalateToken SUP_084_B_meta TCC.TCC_105 with status := .full }

/-- Energetic Impact creates Vigor when a six-power card defends at the same time. -/
def SUP_131_B : CardDef :=
  { WTR.defendTogether SUP_131_B_meta [{ filter := WTR.power6Filter }]
    (.prim (.createToken .controller TCC.TCC_107.id 1)) with status := .full }

/-- Right Behind You, red. -/
def SUP_233_R : CardDef :=
  { WTR.defendTogether SUP_233_R_meta [{ fromHand := true }] (.seqL [
    .grant .self_ (.addDefense (.const 1)) .thisChainLink, .prim (.opt .controller 1) ]) with status := .full }

/-- Right Behind You, yellow. -/
def SUP_234_Y : CardDef :=
  { WTR.defendTogether SUP_234_Y_meta [{ fromHand := true }] (.seqL [
    .grant .self_ (.addDefense (.const 1)) .thisChainLink, .prim (.opt .controller 1) ]) with status := .full }

/-- Right Behind You, blue. -/
def SUP_235_B : CardDef :=
  { WTR.defendTogether SUP_235_B_meta [{ fromHand := true }] (.seqL [
    .grant .self_ (.addDefense (.const 1)) .thisChainLink, .prim (.opt .controller 1) ]) with status := .full }

/-- Tough Leather Boots gain defense while their controller has both token types. -/
def SUP_003 : CardDef :=
  let required := Condition.and_ (WTR.controlsNamedToken ["Toughness"]) (WTR.controlsNamedToken ["Vigor"])
  { WTR.draftCard SUP_003_meta [WTR.tokenDefense required 2] with status := .full }

/-- Plate of Tough Love gains defense while its controller has both token types. -/
def SUP_011 : CardDef :=
  let required := Condition.and_ (WTR.controlsNamedToken ["Confidence"]) (WTR.controlsNamedToken ["Toughness"])
  { WTR.draftCard SUP_011_meta [WTR.tokenDefense required 2] with status := .full }

/-- Laughing Knee-Slappers gain defense while their controller has both token types. -/
def SUP_065 : CardDef :=
  let required := Condition.and_ (WTR.controlsNamedToken ["Might"]) (WTR.controlsNamedToken ["Vigor"])
  { WTR.draftCard SUP_065_meta [WTR.tokenDefense required 2] with status := .full }

/-- Strong Stomach for Adversity gains defense while its controller has both token types. -/
def SUP_073 : CardDef :=
  let required := Condition.and_ (WTR.controlsNamedToken ["Confidence"]) (WTR.controlsNamedToken ["Might"])
  { WTR.draftCard SUP_073_meta [WTR.tokenDefense required 2] with status := .full }

/-- A token of either type powers the attack, which creates both types on a hero hit. -/
def tokenPairAttack (base : CardDef) (names : List String) (first second : CardId) : CardDef :=
  let bonus := Ability.static_ (some (WTR.controlsNamedToken names)) .self_ (.addPower (.const 1))
  let reward := Ability.triggered .onHitHero false none none {
    body := Effect.seqL [
      .prim (.createToken .controller first 1),
      .prim (.createToken .controller second 1) ] }
  WTR.draftCard base [bonus, reward]

/-- Old Leather and Vim. -/
def SUP_008_R : CardDef :=
  { tokenPairAttack SUP_008_R_meta ["Toughness", "Vigor"] SUP_241.id TCC.TCC_107.id with status := .full }

/-- Uplifting Performance. -/
def SUP_016_B : CardDef :=
  { tokenPairAttack SUP_016_B_meta ["Confidence", "Toughness"] SUP_239.id SUP_241.id with status := .full }

/-- Offensive Behavior. -/
def SUP_070_B : CardDef :=
  { tokenPairAttack SUP_070_B_meta ["Might", "Vigor"] TCC.TCC_105.id TCC.TCC_107.id with status := .full }

/-- Spew Obscenities. -/
def SUP_078_Y : CardDef :=
  { tokenPairAttack SUP_078_Y_meta ["Confidence", "Might"] SUP_239.id TCC.TCC_105.id with status := .full }

/-- The Goon attacks gain three power and their hero-hit ability while their controller has three auras. -/
def goonAttack (base : CardDef) (hit : Effect) : CardDef :=
  let condition := Condition.controlledPermanentCountGe { subtypes := [.aura] } 3
  WTR.draftCard base [
    .static_ (some condition) .self_ (.addPower (.const 3)),
    .triggered .onHitHero false none (some condition) { body := hit } ]

/-- Goon Battery taps the hero it hits. -/
def SUP_104_B : CardDef :=
  { goonAttack SUP_104_B_meta (.prim (.tapHeroOrPermanent .defendingHero { types := [.hero] })) with status := .full }

/-- Goon Beatdown makes the crowd boo the attacker. -/
def SUP_105_B : CardDef :=
  { goonAttack SUP_105_B_meta (.prim (.crowdRespond (.player .controller) .boo)) with status := .full }

/-- Goon Tactics destroys the hit hero's top deck card. -/
def SUP_106_B : CardDef :=
  { goonAttack SUP_106_B_meta (.prim (.destroyCards .defendingHero (.deckTop 1))) with status := .full }

/-- Resolve a printed reward for the hero who won by revealing this card. -/
def winClashReward (base : CardDef) (reward : Effect) : CardDef :=
  WTR.draftCard base [.triggered .onWinClashRevealing false none none { body := reward }]

/-- Rapturous Applause, red. -/
def SUP_043_R : CardDef := { winClashReward SUP_043_R_meta (.prim (.crowdRespond (.player .controller) .cheer)) with status := .full }

/-- Rapturous Applause, yellow. -/
def SUP_044_Y : CardDef := { winClashReward SUP_044_Y_meta (.prim (.crowdRespond (.player .controller) .cheer)) with status := .full }

/-- Rapturous Applause, blue. -/
def SUP_045_B : CardDef := { winClashReward SUP_045_B_meta (.prim (.crowdRespond (.player .controller) .cheer)) with status := .full }

/-- Unexpected Backhand, red. -/
def SUP_161_R : CardDef := { winClashReward SUP_161_R_meta (.prim (.dealDamage .physical .defendingHero (.const 1))) with status := .full }

/-- Unexpected Backhand, yellow. -/
def SUP_162_Y : CardDef := { winClashReward SUP_162_Y_meta (.prim (.dealDamage .physical .defendingHero (.const 1))) with status := .full }

/-- Unexpected Backhand, blue. -/
def SUP_163_B : CardDef := { winClashReward SUP_163_B_meta (.prim (.dealDamage .physical .defendingHero (.const 1))) with status := .full }

/-- The next attack action hero hit can destroy an aura chosen by this card's controller. -/
def SUP_220_R : CardDef :=
  { EVR.delayedHitDestruction SUP_220_R_meta { subtypes := [.aura] } 3 with status := .full }

/-- Check the same printed class when calculating live power and when the attack hits a hero. -/
def bashClass (base : CardDef) (printedClass : ClassType) : CardDef :=
  let tag : Supertype := .class_ printedClass
  let aura : CardFilter := { types := [.token], subtypes := [.aura] }
  WTR.draftCard base [
    .static_ (some (.defendedByMatching { supertypes := [tag] })) .self_ (.addPower (.const 1)),
    .triggered .onHitHero false none (some (.activeDefenderSupertype tag)) {
      body := .destroyPermanentChoice .controller aura false .nop .nop (some .defendingHero) } ]

/-- Bash Guardian gains power from Guardian defenders and can destroy their hero's aura token. -/
def SUP_141_R : CardDef := { bashClass SUP_141_R_meta .guardian with status := .full }

/-- Bash Brute gains power from Brute defenders and can destroy their hero's aura token. -/
def SUP_184_R : CardDef := { bashClass SUP_184_R_meta .brute with status := .full }

/-- Tear Down the Idols pressures a defending Revered hero at attack and at hit. -/
def SUP_086_R : CardDef :=
  let revered := Condition.activeDefenderSupertype (.talent .revered)
  { WTR.draftCard SUP_086_R_meta [
      .triggered .onAttackHero false none (some revered) { body := .prim (.intimidate .defendingHero) },
      .triggered .onHitHero false none (some revered) {
        body := .prim (.discardChoice .defendingHero .any (.const 1)) } ]
    with status := .full }

/-- Sadistic Scowl powers the next attack and intimidates the declared hero. -/
def SUP_095_R : CardDef := { WTR.draftCard SUP_095_R_meta [] (some {
    targets := [{ kind := .hero }]
    body := .seqL [
      .grant (.nextAttack .any) (.addPower (.const 5)) .thisTurn,
      .prim (.intimidate (.ownerOfSlot 0)) ] }) with status := .full }

/-- Steal Victory acquires an aura token from the attacking hero when it defends. -/
def SUP_069_B : CardDef := { WTR.draftCard SUP_069_B_meta [
    .triggered .onDefend false none none {
      body := .prim (.transferPermanent .attackingHero .controller { types := [.token], subtypes := [.aura] }) } ]
  with status := .full }

/-- Gang Robbery steals an aura token and benefits from its controller's current aura count. -/
def SUP_085_Y : CardDef := { WTR.draftCard SUP_085_Y_meta [
    .triggered .onAttackHero false none none {
      body := .prim (.transferPermanent .defendingHero .controller { types := [.token], subtypes := [.aura] }) },
    .static_ (some (.controlledPermanentCountGe { subtypes := [.aura] } 3)) .self_ (.addPower (.const 3)) ]
  with status := .full }

/-- Wind Up the Crowd may be discarded from hand to create both printed aura tokens. -/
def SUP_006_B : CardDef := { WTR.draftCard SUP_006_B_meta [
    .activated .instant false {} [{ cost := .discardSelf }] none false {
      body := .seqL [
        .prim (.createToken .controller SUP_241.id 1),
        .prim (.createToken .controller TCC.TCC_107.id 1) ] } ] with status := .full }

/-- These helmets receive their printed crowd response when they actually defend. -/
def crowdDefendingEquipment (base : CardDef) (response : CrowdResponse) : CardDef :=
  WTR.draftCard base [.triggered .onDefend false none none {
    body := .prim (.crowdRespond (.player .controller) response) }]

/-- Helm of the Adored. -/
def SUP_017 : CardDef := { crowdDefendingEquipment SUP_017_meta .cheer with status := .full }

/-- Horns of the Despised. -/
def SUP_079 : CardDef := { crowdDefendingEquipment SUP_079_meta .boo with status := .full }

/-- Empowering Ruckus rewards a cheer this turn. -/
def SUP_039_Y : CardDef :=
  { WTR.draftCard SUP_039_Y_meta
      [.static_ (some (.crowdResponseThisTurn .cheer)) .self_ (.addPower (.const 1))] with status := .full }

/-- Low Blow rewards a boo this turn. -/
def SUP_110_R : CardDef :=
  { WTR.draftCard SUP_110_R_meta
      [.static_ (some (.crowdResponseThisTurn .boo)) .self_ (.addPower (.const 3))] with status := .full }

/-- At six live power, Smashing Ground can destroy one card in the hero's arsenal on hit. -/
def SUP_132_B : CardDef :=
  { WTR.draftCard SUP_132_B_meta [.triggered (.onHitHeroAtPower 6) false none none {
      body := .prim (.destroyOneArsenal .defendingHero) } ] with status := .full }

/-- Flex Speed gets Go Again while it has six or more power. -/
def flexSpeed (base : CardDef) : CardDef :=
  WTR.draftCard base [.static_ none .self_ (.goAgainAtPower 6)]

/-- Flex Speed, red. -/
def SUP_146_R : CardDef := { flexSpeed SUP_146_R_meta with status := .full }

/-- Flex Speed, yellow. -/
def SUP_147_Y : CardDef := { flexSpeed SUP_147_Y_meta with status := .full }

/-- Flex Speed, blue. -/
def SUP_148_B : CardDef := { flexSpeed SUP_148_B_meta with status := .full }

/-- Flex Strength gains three power once it reaches six without this bonus. -/
def flexStrength (base : CardDef) : CardDef :=
  WTR.draftCard base [.static_ none .self_ (.addPowerAtThreshold 6 3)]

/-- Flex Strength, red. -/
def SUP_149_R : CardDef := { flexStrength SUP_149_R_meta with status := .full }

/-- Flex Strength, yellow. -/
def SUP_150_Y : CardDef := { flexStrength SUP_150_Y_meta with status := .full }

/-- Flex Strength, blue. -/
def SUP_151_B : CardDef := { flexStrength SUP_151_B_meta with status := .full }

/-- Olympia's Golden equipment counts as Gold while its static ability is functional. -/
def goldenEquipment (base : CardDef) : CardDef :=
  WTR.draftCard base [.static_ none .self_ .countsAsGold]

/-- Golden Galea. -/
def SUP_247 : CardDef := { goldenEquipment SUP_247_meta with status := .full }

/-- Golden Heart Plate. -/
def SUP_248 : CardDef := { goldenEquipment SUP_248_meta with status := .full }

/-- Golden Gauntlets. -/
def SUP_249 : CardDef := { goldenEquipment SUP_249_meta with status := .full }

/-- Golden Gait. -/
def SUP_250 : CardDef := { goldenEquipment SUP_250_meta with status := .full }

/-- An aura makes the crowd react at entry and exit and expires at its owner's next turn start. -/
def crowdAtEntryAndExit (base : CardDef) (response : CrowdResponse) : CardDef :=
  let crowd : EffectDef := { body := .prim (.crowdRespond (.player .controller) response) }
  WTR.draftCard base [
    .triggered .onEnterArena false none none crowd,
    .triggered .onLeaveArena false none none crowd,
    .triggered .onStartOfTurn false none none { body := .prim (.destroy .self_) } ]

/-- Cheers! cheers its player once when it enters and once when it leaves. -/
def SUP_055_B : CardDef := { crowdAtEntryAndExit SUP_055_B_meta .cheer with status := .full }

/-- Booze! boos its player once when it enters and once when it leaves. -/
def SUP_117_B : CardDef := { crowdAtEntryAndExit SUP_117_B_meta .boo with status := .full }

/-- Jaws of Victory rewards a cheer and can earn it by attacking a hero with higher life. -/
def SUP_005_R : CardDef :=
  { WTR.draftCard SUP_005_R_meta [
    .triggered .onAttackHero false none (some (.compareLifeToDefendingHero .lt)) {
      body := .prim (.crowdRespond (.player .controller) .cheer) },
    .static_ (some (.crowdResponseThisTurn .cheer)) .self_ (.grantKeyword .goAgain) ] with status := .full }

/-- Up on a Pedestal can recover either a Revered or a Guardian attack on entry and departure. -/
def SUP_014_B : CardDef :=
  let eligible := { CardFilter.attackAction with anySupertypes := [.talent .revered, .class_ .guardian] }
  let recover : EffectDef := { body := .prim (.putGraveyardCardOnDeck .controller eligible) }
  { suspenseAura SUP_014_B_meta [
    .triggered .onEnterArena false none none recover, .triggered .onLeaveArena false none none recover ]
    with status := .full }

/-- Sacrifice the equipment if its player's life compares as required to every other living hero. -/
def gearForLifeRanking (base token : CardDef) (ordering : Ordering) : CardDef :=
  WTR.draftCard base [.activated .action false { actionPoints := 1, resources := 3 }
    [{ cost := .destroySelf }] (some (.compareLifeToOtherHeroes ordering)) true {
      body := .prim (.createToken .controller token.id 3) } ]

/-- Hold Firm creates three Toughness if its controller has strictly the least life. -/
def SUP_018 : CardDef := { gearForLifeRanking SUP_018_meta SUP_241 .lt with status := .full }

/-- Crowd Goes Wild costs three fewer resources after a cheer. -/
def SUP_019_Y : CardDef :=
  { WTR.draftCard SUP_019_Y_meta [
    .static_ (some (.crowdResponseThisTurn .cheer)) .self_ (.modifyCost (-3)) ] with status := .full }

/-- Tame the Beastly Behavior gets stronger attacking a Reviled hero and bottoms their arsenal on hit. -/
def SUP_024_R : CardDef :=
  let reviled := some (Condition.activeDefenderSupertype (.talent .reviled))
  { WTR.draftCard SUP_024_R_meta [
    .triggered .onAttackHero false none reviled { body := .grant .self_ (.addPower (.const 1)) .thisChainLink },
    .triggered .onHitHero false none reviled { body := .prim (.putArsenalOnDeckBottom .defendingHero) } ]
    with status := .full }

/-- A blocker gets more defense after the matching crowd response, while it is defending. -/
def crowdDefense (response : CrowdResponse) (amount : Int) : Ability :=
  .static_ (some (.and_ .sourceDefending (.crowdResponseThisTurn response))) .self_ (.addDefense (.const amount))

/-- Turning Point can earn a cheer when blocking and gets defense whenever it has one. -/
def SUP_015_B : CardDef :=
  { WTR.draftCard SUP_015_B_meta [
    .triggered .onDefend false none none {
      body := .ifThen (.compareLifeToAttackingHero .lt)
        (.prim (.crowdRespond (.player .controller) .cheer)) .nop },
    crowdDefense .cheer 3 ] with status := .full }

/-- Darling of the Crowd rewards a cheer. -/
def SUP_061_Y : CardDef :=
  { WTR.draftCard SUP_061_Y_meta [crowdDefense .cheer 1] with status := .full }

/-- Mightybone Knuckles creates three Might if its controller has strictly the most life. -/
def SUP_080 : CardDef := { gearForLifeRanking SUP_080_meta TCC.TCC_105 .gt with status := .full }

/-- Disdainful Delight rewards a boo. -/
def SUP_123_Y : CardDef :=
  { WTR.draftCard SUP_123_Y_meta [crowdDefense .boo 1] with status := .full }

/-- Attacking rewards a cheer, while defending checks for six defense at resolution. -/
def crowdAttackAndBlock (base : CardDef) (defend : Prim) : CardDef :=
  WTR.draftCard base [
    .triggered .onAttack false none none {
      body := .ifThen (.crowdResponseThisTurn .cheer) (.prim (.createToken .controller SUP_241.id 1)) .nop },
    .triggered .onDefend false none none {
      body := .ifThen .sourceDefending (.ifThen (.sourceDefenseAtLeast 6) (.prim defend) .nop) .nop } ]

/-- Disarm makes the attacking hero choose a hand card to put on their deck's bottom. -/
def SUP_030_Y : CardDef :=
  { crowdAttackAndBlock SUP_030_Y_meta (.putHandOnDeck .attackingHero .bottom) with status := .full }

/-- Disembody makes the attacking hero choose one of their auras to put on the bottom. -/
def SUP_031_R : CardDef :=
  { crowdAttackAndBlock SUP_031_R_meta
    (.putSelectedCardOnDeckBottom .attackingHero (.permanent { subtypes := [.aura] })) with status := .full }

/-- Disperse makes the attacking hero choose an arsenal card to put on their deck's bottom. -/
def SUP_032_B : CardDef :=
  { crowdAttackAndBlock SUP_032_B_meta (.putSelectedCardOnDeckBottom .attackingHero (.arsenal true))
    with status := .full }

/-- Will of the Crowd improves action cards that are defending the current link. -/
def SUP_035_B : CardDef :=
  { WTR.draftCard SUP_035_B_meta [.triggered .onDefend false none none {
    body := .ifThen (.crowdResponseThisTurn .cheer)
      (.grant (.matchingDefenders { types := [.action] }) (.addDefense (.const 3)) .thisChainLink) .nop }]
    with status := .full }

/-- Concealed Object earns a boo on entry and can tap to strengthen a selected attack. -/
def SUP_097_B : CardDef :=
  { WTR.draftCard SUP_097_B_meta [
    .triggered .onEnterArena false none none { body := .prim (.crowdRespond (.player .controller) .boo) },
    .activated .instant false {} [{ cost := .tapSource }] none false {
      targets := [{ kind := .anyAttack }]
      body := .grant (.obj (.slot 0)) (.addPower (.const 1)) .thisChainLink },
    .triggered .onStartOfEndPhase false none none { body := .prim (.destroy .self_) } ] with status := .full }

/-- Sit! gets three defense when it blocks a Brute attack. -/
def SUP_210_R : CardDef :=
  { WTR.draftCard SUP_210_R_meta [.triggered (.onDefendAttack (.attackSupertype (.class_ .brute))) false none none {
    body := .grant .self_ (.addDefense (.const 3)) .thisChainLink }] with status := .full }

/-- These attacks get an extra point once other modifiers put them above their base power. -/
def stagedAttack (base : CardDef) (trigger : Trigger) (reward : Effect) : CardDef :=
  WTR.draftCard base [.static_ none .self_ (.addPowerAboveBase 1),
    .triggered trigger false none none { body := reward }]

/-- Show of Strength loses a point for every defending card with at least six live power. -/
def SUP_128_R : CardDef :=
  { WTR.draftCard SUP_128_R_meta [.static_ none .self_ (.addPowerPerDefenderWithPower 6 (-1))]
    with status := .full }

/-- Challenge the Alpha grows against a Brute hero and penalizes its controller for a large discard. -/
def SUP_129_Y : CardDef :=
  let brute := Condition.activeDefenderSupertype (.class_ .brute)
  let power := Effect.grant .self_ (.addPower (.const 2)) .thisChainLink
  let penalty := Effect.prim (.loseLife .controller (.const 2))
  { WTR.draftCard SUP_129_Y_meta [
      .triggered .onAttackHero false none (some brute) { body := power },
      .triggered .onHitHero false none (some brute) {
        body := .discardChosen .defendingHero .any WTR.power6Filter penalty .nop } ]
    with status := .full }

/-- No Tall Tales restricts the hit hero's owned cards during their next action phase at Tower power. -/
def SUP_170_Y : CardDef :=
  { stagedAttack SUP_170_Y_meta (.onHitHeroAtPower 13)
      (.grant (.player .defendingHero) .cantGainOwnedCardGoAgain .nextActionPhase)
    with status := .full }

/-- Cut a Long Story Short makes the hit hero discard their hand at Tower power. -/
def SUP_172_Y : CardDef :=
  { stagedAttack SUP_172_Y_meta (.onHitHeroAtPower 13) (.prim (.discardHand .defendingHero))
    with status := .full }

/-- Cut Off at the Knees destroys the hit hero's top three cards at Tower power. -/
def SUP_173_Y : CardDef :=
  { stagedAttack SUP_173_Y_meta (.onHitHeroAtPower 13) (.prim (.destroyCards .defendingHero (.deckTop 3)))
    with status := .full }

/-- Cut the Small Talk destroys the hit hero's auras at Tower power. -/
def SUP_174_Y : CardDef :=
  { stagedAttack SUP_174_Y_meta (.onHitHeroAtPower 13)
      (.prim (.destroyCards .defendingHero (.permanents { subtypes := [.aura] })))
    with status := .full }

/-- Short Shrift lets a crushed hero choose and discard a card. -/
def SUP_192_Y : CardDef :=
  { stagedAttack SUP_192_Y_meta .onCrush (.prim (.discardChoice .defendingHero .any (.const 1)))
    with status := .full }

/-- Small Problem destroys a chosen aura of the hero it Crushes. -/
def SUP_193_Y : CardDef :=
  { stagedAttack SUP_193_Y_meta .onCrush
      (.destroyPermanentChoice .controller { subtypes := [.aura] } false .nop .nop (some .defendingHero))
    with status := .full }

/-- Wee Wrecking Ball destroys one card in the Crushed hero's arsenal. -/
def SUP_194_Y : CardDef :=
  { stagedAttack SUP_194_Y_meta .onCrush (.prim (.destroyOneArsenal .defendingHero))
    with status := .full }

/-- Tempest Palm Gustwave rewards the named predecessor and the third or a later link separately. -/
def SUP_246_Y : CardDef :=
  { WTR.draftCard SUP_246_Y_meta [
    .static_ (some (.prevChainLinkNamed "Surging Strike")) .self_ (.addPower (.const 2)),
    .static_ (some (.chainLinkAtLeast 3)) .self_ (.grantKeyword .goAgain) ] with status := .full }

/-- The Clash winner creates a token, then the defending player may bottom their own revealed card. -/
def smashupClash (base token : CardDef) : CardDef :=
  WTR.draftCard base [.triggered .onDefend false none none {
    body := .prim (.clash .attackingHero (.winnerToken token.id) true) }]

/-- Tough Smashup, red. -/
def SUP_046_R : CardDef := { smashupClash SUP_046_R_meta SUP_241 with status := .full }

/-- Tough Smashup, yellow. -/
def SUP_047_Y : CardDef := { smashupClash SUP_047_Y_meta SUP_241 with status := .full }

/-- Tough Smashup, blue. -/
def SUP_048_B : CardDef := { smashupClash SUP_048_B_meta SUP_241 with status := .full }

/-- Vigorous Smashup, red. -/
def SUP_164_R : CardDef := { smashupClash SUP_164_R_meta TCC.TCC_107 with status := .full }

/-- Vigorous Smashup, yellow. -/
def SUP_165_Y : CardDef := { smashupClash SUP_165_Y_meta TCC.TCC_107 with status := .full }

/-- Vigorous Smashup, blue. -/
def SUP_166_B : CardDef := { smashupClash SUP_166_B_meta TCC.TCC_107 with status := .full }

/-- Create one token for each group of cards of the given class that joins the attack's defense. -/
def familiarDefenseReward (base token : CardDef) (cardClass : ClassType) : CardDef :=
  let filter : CardFilter := { supertypes := [.class_ cardClass] }
  WTR.draftCard base [.triggered (.onDefendedBy filter) false none none {
    body := .prim (.createToken .controller token.id 1) }]

/-- Story Beats may add or remove a counter from a controlled Suspense Aura when it attacks or defends. -/
def storyBeats (base : CardDef) : CardDef :=
  let filter : CardFilter := { subtypes := [.aura], keywords := [.suspense] }
  let add := Effect.prim (.addCounterToControlledPermanent filter suspenseCounter 1)
  let remove := Effect.prim (.choosePermanentCounterRemoval .controller suspenseCounter filter (optional := false))
  let body := Effect.ifThen (.controlledPermanentCountGe filter 1)
    (.chooseOne (EffectList.ofList [add, remove, .nop])) .nop
  WTR.draftCard base [.triggered .onAttack false none none { body },
    .triggered .onDefend false none none { body }]

/-- Story Beats, red. -/
def SUP_181_R : CardDef := { storyBeats SUP_181_R_meta with status := .full }

/-- Story Beats, yellow. -/
def SUP_182_Y : CardDef := { storyBeats SUP_182_Y_meta with status := .full }

/-- Story Beats, blue. -/
def SUP_183_B : CardDef := { storyBeats SUP_183_B_meta with status := .full }

/-- The Suspense is Killing Me strengthens the controller's first attack each turn. -/
def SUP_207_B : CardDef :=
  { suspenseAura SUP_207_B_meta [.static_ none (.attackOrdinal 1) (.addPower (.const 1))] with status := .full }

/-- What Happens Next? discounts the controller's first card with cost 1 or more each turn. -/
def SUP_209_B : CardDef :=
  { suspenseAura SUP_209_B_meta [.static_ none .self_ (.discountFirstCardWithPositiveCost 1)] with status := .full }

/-- Transform each successfully destroyed token of the named kind into a token for the caster. -/
def convertTokens (base : CardDef) (kind : String) (token : CardId) : CardDef :=
  let filter : CardFilter := { types := [.token], nameIn := [kind] }
  WTR.draftCard base [] (some {
    body := .prim (.choosePermanentsToDestroy filter (.const 3) (createPerDestroyed := some token)) })

/-- Renounce Violence turns up to three Might tokens into Toughness. -/
def SUP_025_B : CardDef := { convertTokens SUP_025_B_meta "Might" SUP_241.id with status := .full }

/-- Rip Up Their Virtues turns up to three Toughness tokens into Might. -/
def SUP_088_B : CardDef := { convertTokens SUP_088_B_meta "Toughness" TCC.TCC_105.id with status := .full }

/-- To Be Continued... prevents one damage on the first event its replacement applies to each turn. -/
def SUP_208_B : CardDef :=
  { suspenseAura SUP_208_B_meta [.static_ none .self_ (.preventFirstDamageEachTurn 1)] with status := .full }

/-- Familiar Stench rewards a batch of Brute defenders with Vigor. -/
def SUP_142_R : CardDef := { familiarDefenseReward SUP_142_R_meta TCC.TCC_107 .brute with status := .full }

/-- Familiar Story rewards a batch of Guardian defenders with Confidence. -/
def SUP_185_R : CardDef := { familiarDefenseReward SUP_185_R_meta SUP_239 .guardian with status := .full }

/-- Untap a controlled Cog to power the attack or give it Go Again. -/
def SUP_254_R : CardDef :=
  { WTR.draftCard SUP_254_R_meta [.activated .instant true {}
    [{ cost := .setPermanentTapped { subtypes := [.cog] } false }]
    none false { body := WTR.powerOrGoAgain 1 }] with status := .full }

/-- After receiving a cheer, sacrifice Tiara of Suspense to sustain one Aura with Suspense. -/
def SUP_272 : CardDef :=
  { WTR.draftCard SUP_272_meta [.activated .instant false {} [{ cost := .destroySelf }]
    (some (.crowdResponseThisTurn .cheer)) false {
      body := .prim (.addCounterToControlledPermanent { subtypes := [.aura], keywords := [.suspense] }
        suspenseCounter 1) }] with status := .full }

/-- Dramatic Pause declares one defending action card when the Aura enters the arena. -/
def dramaticPause (base : CardDef) (amount : Nat) : CardDef :=
  suspenseAura base [.triggered .onEnterArena false none none {
    targets := [{ kind := .cardDefendingAttack .any, filter := { types := [.action] } }]
    body := .grant (.obj (.slot 0)) (.addDefense (.const (Int.ofNat amount))) .thisChainLink }]

/-- Dramatic Pause, red. -/
def SUP_198_R : CardDef := { dramaticPause SUP_198_R_meta 3 with status := .full }

/-- Dramatic Pause, yellow. -/
def SUP_199_Y : CardDef := { dramaticPause SUP_199_Y_meta 2 with status := .full }

/-- Dramatic Pause, blue. -/
def SUP_200_B : CardDef := { dramaticPause SUP_200_B_meta 1 with status := .full }

/-- No Hero Stands Alone uses Toughness history in every zone. -/
def SUP_020_Y : CardDef :=
  let base := { SUP_020_Y_meta with front := { SUP_020_Y_meta.front with keywords := [] } }
  let toughness := Condition.controlledTokenThisTurn SUP_241.id
  { WTR.draftCard base [
    .static_ (some toughness) .self_ (.addDefense (.const 3)),
    .static_ (some toughness) .self_ (.grantKeyword .ambush) ] with status := .full }

/-- Trade the specified attacking hero's token for the defender's reward. -/
def crowdTrap (base : CardDef) (talent : Talent) (input : String) (output : CardId) : CardDef :=
  let token : CardFilter := { types := [.token], nameIn := [input] }
  WTR.draftCard base [.triggered .onDefend false none (some (.activeAttackerSupertype (.talent talent))) {
    body := .destroyPermanentChoice .controller token false
      (.prim (.createToken .controller output 1)) .nop (some .attackingHero) }]

/-- Not So Mighty trades a Reviled attacker's Might for a Toughness. -/
def SUP_062_B : CardDef := { crowdTrap SUP_062_B_meta .reviled "Might" SUP_241.id with status := .full }

/-- Not So Tuff trades a Revered attacker's Toughness for a Might. -/
def SUP_124_B : CardDef := { crowdTrap SUP_124_B_meta .revered "Toughness" TCC.TCC_105.id with status := .full }

/-- Helm of Hindsight targets an attack action in its controller's graveyard before paying the cost. -/
def SUP_211 : CardDef :=
  { WTR.draftCard SUP_211_meta [
    .activated .instant false { resources := 3 } [{ cost := .destroySelf }] none false {
      targets := [{ kind := .cardInZone .controller .graveyard, filter := .attackAction }]
      body := .prim (.moveCard (.slot 0) .deck .top true) } ] with status := .full }

/-- Visit the Boneyard chooses a high-power card on resolution and creates a Vigor token. -/
def SUP_139_B : CardDef :=
  { WTR.draftCard SUP_139_B_meta [] (some { body := .seqL [
    .prim (.putGraveyardCardOnDeck .controller WTR.power6Filter (mayDecline := false)),
    .prim (.createToken .controller TCC.TCC_107.id 1) ] }) with status := .full }

/-- Arrogant Showboating counts only defending cards currently controlled by opponents. -/
def SUP_096_B : CardDef :=
  { WTR.draftCard SUP_096_B_meta [] (some {
    body := .prim (.createTokenAmount .controller TCC.TCC_105.id (.defendingCardsOnChain true)) })
    with status := .full }

/-- Blood Follows Blade gives a Sword attack Go Again and its controller a Sellsword on hit. -/
def SUP_252_Y : CardDef :=
  let sword := ModScope.obj (.slot 0)
  let create := Effect.prim (.createToken .controller HVY.HVY_134.id 1)
  { WTR.draftCard SUP_252_Y_meta [] (some {
    targets := [{ kind := .weaponAttack, filter := { subtypes := [.sword] } }]
    body := .seqL [.grant sword (.grantKeyword .goAgain) .thisChainLink,
      .grant sword (.grantTrigger .onHit none create) .thisChainLink] }) with status := .full }

/-- Authority of Ataya raises opponents' defense reaction play costs when pitched. -/
def SUP_000_B : CardDef :=
  { WTR.draftCard SUP_000_B_meta [.triggered .onPitch false none none {
      body := .prim (.taxCardPlaysThisTurn 1 { types := [.defenseReaction] } true) }]
    with status := .full }

/-- Disturb the Peace forbids Guardian Aura defenders and destroys an Aura of the Guardian hero hit. -/
def SUP_130_R : CardDef :=
  let guardian := Supertype.class_ .guardian
  let aura : CardFilter := { subtypes := [.aura] }
  { WTR.draftCard SUP_130_R_meta [
      .static_ none .self_ (.forbidMatchingDefender { aura with supertypes := [guardian] }),
      .triggered .onHitHero false none (some (.activeDefenderSupertype guardian)) {
        body := .destroyPermanentChoice .controller aura false .nop .nop (some .defendingHero) } ]
    with status := .full }

/-- Turn Heads targets a Brute hero on leaving the arena and skips their next end-phase untap. -/
def SUP_176_B : CardDef :=
  { suspenseAura SUP_176_B_meta [.triggered .onLeaveArena false none none {
      targets := [{ kind := .livingCard false, filter := { types := [.hero], supertypes := [.class_ .brute] } }]
      body := .ifThen (.heroInGame (.ownerOfSlot 0))
        (.prim (.tapCards (.heroSkipNextEndPhaseUntap (.ownerOfSlot 0)))) .nop }]
    with status := .full }

/-- Who Blinks First can destroy an installed Aura controlled by a Guardian hero. -/
def SUP_177_B : CardDef :=
  { suspenseAura SUP_177_B_meta [.triggered .onLeaveArena false none none {
      body := .prim (.destroyCards .controller (.destroyAuraOfHeroClass .guardian)) }]
    with status := .full }

/-- Angelic Attendant awakens a controlled Figment, then goes to its controller's Soul. -/
def SUP_265_Y : CardDef :=
  { WTR.draftCard SUP_265_Y_meta [] (some {
    targets := [{ kind := .permanent .controller, filter := { subtypes := [.figment] } }]
    body := .seqL [.prim (.transform (.awaken (.slot 0))), .prim (.moveCard .self_ .soul .top false)] })
    with status := .full }

/-- Parched Terrain prevents all life gain while its controller pays for it with red cards. -/
def SUP_260_R : CardDef :=
  { WTR.draftCard SUP_260_R_meta [.static_ none .self_ (.preventLifeGain false),
    WTR.graveyardMaintenance (.named "sand") { color := some .red } ] with status := .full }

/-- Adaptive Alpha Mold can also be equipped to an opponent's empty armor slot. -/
def SUP_253 : CardDef :=
  { WTR.draftCard SUP_253_meta [WTR.modularEquipmentAction true] with status := .full }

/-- Tuffnut can pitch a high-power deck card to get cheered, and makes a Toughness when cheered. -/
def tuffnut (base : CardDef) : CardDef :=
  WTR.draftCard base [
    .activated .instant false {} [{ cost := .tapHero }] none false {
      body := .prim (.lookAtDeckTop .controller (.pitchTop WTR.power6Filter (.crowd .cheer))) },
    .triggered (.onCrowdResponse .cheer) false none none {
      body := .prim (.createToken .controller SUP_241.id 1) }]

/-- Tuffnut, Bumbling Hulkster. -/
def SUP_001 : CardDef := { tuffnut SUP_001_meta with status := .full }

/-- Tuffnut. -/
def SUP_002 : CardDef := { tuffnut SUP_002_meta with status := .full }

/-- Pleiades can spend a Suspense counter to sustain an Aura and creates Confidence whenever cheered. -/
def pleiades (base : CardDef) : CardDef :=
  let aura : CardFilter := { subtypes := [.aura] }
  WTR.draftCard base [
    .activated .instant false {} [{ cost := .tapHero }, { cost := .removeCountersFrom aura suspenseCounter 1 }]
      none false {
        body := .prim (.addCounterToControlledPermanent { aura with keywords := [.suspense] }
          suspenseCounter 1 (optional := true)) },
    .triggered (.onCrowdResponse .cheer) false none none {
      body := .prim (.createToken .controller SUP_239.id 1) }]

/-- Pleiades, Superstar. -/
def SUP_009 : CardDef := { pleiades SUP_009_meta with status := .full }

/-- Pleiades. -/
def SUP_010 : CardDef := { pleiades SUP_010_meta with status := .full }

/-- Unwavering Resolve gains power with an empty deck and Go Again against three defenders. -/
def SUP_218_R : CardDef :=
  { WTR.draftCard SUP_218_R_meta [
    .static_ (some (.zoneEmpty .controller .deck)) .self_ (.addPower (.const 4)),
    .static_ (some (.defendedByCardCountGe 3)) .self_ (.grantKeyword .goAgain) ] with status := .full }

/-- Beat the Same Drum repeats each token type its caster controlled earlier in this turn. -/
def SUP_219_B : CardDef :=
  let tokens := [HVY.HVY_240.id, SUP_239.id, TCC.TCC_105.id, SUP_241.id, TCC.TCC_107.id]
  let create := tokens.map fun id =>
    Effect.ifThen (.controlledTokenThisTurn id) (.prim (.createToken .controller id 1)) .nop
  { WTR.draftCard SUP_219_B_meta [] (some { body := .seqL create }) with status := .full }

/-- Fix the Match secretly selects a top card, then awards Might for each clash on defense. -/
def SUP_082_Y : CardDef :=
  { WTR.draftCard SUP_082_Y_meta [
      .triggered .onAttack false none none { body := .prim (.searchDeckToTop .controller .any (reveal := false)) },
      .triggered .onEachDefendingCard false none none {
        body := .prim (.clash .defendingHero (.winnerToken TCC.TCC_105.id)) } ] with status := .full }

/-- Reckless Stampede rewards a clash win with damage and lets both heroes bottom their reveal. -/
def SUP_127_R : CardDef :=
  { WTR.draftCard SUP_127_R_meta [.triggered .onEachDefendingCard false none none {
      body := .prim (.clash .defendingHero (.winnerDamageAndEachMayBottom 1)) }] with status := .full }

/-- Check the talent of live defenders for power and of the hit hero for an independent reward. -/
def talentFight (base : CardDef) (talent : Talent) (reward : Effect) : CardDef :=
  let tag := Supertype.talent talent
  WTR.draftCard base [
    .static_ (some (.defendedByMatching { supertypes := [tag] })) .self_ (.addPower (.const 1)),
    .triggered .onHitHero false none (some (.activeDefenderSupertype tag)) { body := reward } ]

/-- Fight Fair returns itself to its owner's deck after hitting a Reviled hero. -/
def SUP_033_R : CardDef :=
  { talentFight SUP_033_R_meta .reviled (.prim (.moveCard .self_ .deck .bottom false)) with status := .full }

/-- Fight Dirty destroys the top card of a Revered hero's deck on a hit. -/
def SUP_089_R : CardDef :=
  { talentFight SUP_089_R_meta .revered (.destroyDeckTop .defendingHero .any .nop) with status := .full }

/-- Bark Obscenities strengthens the next attack against a Guardian hero. -/
def SUP_167_R : CardDef := { WTR.draftCard SUP_167_R_meta [] (some {
  body := .grant (.nextAttackTargetingHeroClass .guardian) (.addPower (.const 4)) .thisTurn })
  with status := .full }

/-- Ironfist Revelation may expose a face-down Crush card and add a power counter to it. -/
def SUP_168 : CardDef := { WTR.draftCard SUP_168_meta [.triggered .onDefend false none none {
  body := .prim (.chooseArsenalToTurnFaceUp .controller true
    (filter := some { keywords := [.crush] }) (counter := some .plusOnePower)) }]
  with status := .full }


/-- Build all subsets of the three printed effects in their original order. -/
def charmModes (first second third : ModeSpec) : List ModeSpec :=
  (List.range 8).map fun mask =>
    let selected := ([first, second, third].zipIdx.filter (fun (_, index) => mask.testBit index)).map Prod.fst
    { label := some (if selected.isEmpty then "Choose no modes" else
        String.intercalate " / " (selected.filterMap (·.label)))
      targets := selected.flatMap (·.targets)
      body := .seqL (selected.map (·.body)) }

/-- Show which response the chosen mode will give its controller. -/
def crowdMode (response : CrowdResponse) : ModeSpec :=
  { label := some (if response == .cheer then "The crowd cheers" else "The crowd boos")
    body := .prim (.crowdRespond (.player .controller) response) }

/-- Destroy one matching token without declaring a target when playing. -/
def destroyTokenMode (names : List String) (label : String) : ModeSpec :=
  { label := some label
    body := .prim (.destroyCards .controller (.onePermanent { types := [.token], nameIn := names })) }

/-- Numbskull Charm resolves the chosen destruction, cheer, and pitch in printed order. -/
def SUP_007_Y : CardDef :=
  let modes := charmModes (destroyTokenMode ["Confidence", "Might"] "Destroy a Confidence or Might token") (crowdMode .cheer)
    { label := some "Pitch the top card", body := .prim (.lookAtDeckTop .controller (.pitchTop WTR.power6Filter (.token TCC.TCC_107.id))) }
  { WTR.draftCard SUP_007_Y_meta [] (some { modes }) with status := .full }

/-- Cries of Encore can unlock one Suspense Aura play from the graveyard on a cheered hit. -/
def SUP_012_R : CardDef :=
  let cheer := (crowdMode .cheer).body
  let suspense : CardFilter := { subtypes := [.aura], keywords := [.suspense] }
  { WTR.draftCard SUP_012_R_meta [
    .triggered .onAttackHero false none none {
      body := .ifThen (.compareLifeToHero .defendingHero .lt) cheer .nop },
    .triggered .onHitHero false none (some (.crowdResponseThisTurn .cheer)) {
      body := .prim (.prepareGraveyardPlay (.oneMatching suspense)) } ] with status := .full }

/-- Thespian Charm can return a controlled aura as well as destroy a token and cheer. -/
def SUP_013_Y : CardDef :=
  let modes := charmModes (destroyTokenMode ["Might", "Vigor"] "Destroy a Might or Vigor token") (crowdMode .cheer)
    { label := some "Return a controlled aura", body := .prim (.permanentControl (.returnControlledToHand { subtypes := [.aura] })) }
  { WTR.draftCard SUP_013_Y_meta [] (some { modes }) with status := .full }

/-- A Good Clean Fight suppresses cards owned by each hero attacked by this card while it is on the chain. -/
def SUP_021_R : CardDef :=
  { WTR.draftCard SUP_021_R_meta [.static_ none .self_ .suppressDefendingHeroOwnedAbilities] with status := .full }

/-- A defending action card on any link that remains on the combat chain. -/
def defendingActionTarget : TargetSpec :=
  { kind := .cardDefendingAttack .any, filter := { types := [.action] } }

/-- Never Give Up can be paid from the graveyard after a cheer while strictly behind on life. -/
def SUP_026_Y : CardDef :=
  let requirement : Condition :=
    .and_ .sourceInGraveyard (.and_ .lessLifeThanEachOpponent (.crowdResponseThisTurn .cheer))
  { WTR.draftCard SUP_026_Y_meta [
    .activated .instant false { resources := 2 } [{ cost := .putSelfOnDeckBottom }] (some requirement) false {
      targets := [defendingActionTarget]
      body := .grant (.obj (.slot 0)) (.addDefense (.const 3)) .thisChainLink } ] with status := .full }

/-- Shining Courage cheers whether or not its player chooses a defending action card. -/
def SUP_034_R : CardDef :=
  let cheer := (crowdMode .cheer).body
  { WTR.draftCard SUP_034_R_meta [] (some { modes := [
    { label := some "Cheer", body := cheer },
    { label := some "Strengthen a defending action card and cheer", targets := [defendingActionTarget]
      body := .seqL [.grant (.obj (.slot 0)) (.addDefense (.const 3)) .thisTurn, cheer] } ] })
    with status := .full }

/-- Heroic Grit gives the next attack a live bonus and creates a Toughness token. -/
def SUP_056_Y : CardDef :=
  { WTR.draftCard SUP_056_Y_meta [] (some { body := .seqL [
    .grant (.nextAttack .any) (.addPowerPerControlledToken "Toughness") .thisTurn,
    .prim (.createToken .controller SUP_241.id 1) ] }) with status := .full }


/-- Outside Interference is discarded as an instant cost to access a Reviled inventory attack. -/
def SUP_066_B : CardDef :=
  let eligible : CardFilter := { CardFilter.attackAction with supertypes := [.talent .reviled] }
  { WTR.draftCard SUP_066_B_meta [
    .activated .instant false {} [{ cost := .discardSelf }] none false {
      body := .prim (.privateCardMove (.revealInventoryToHand eligible)) } ] with status := .full }

/-- Choose a named token controlled by an opponent during resolution. -/
def stealTokenMode (names : List String) (label : String) : ModeSpec :=
  { label := some label
    body := .prim (.permanentControl (.stealOpposing { types := [.token], nameIn := names })) }

/-- Let the chosen living hero discard a card to avoid the consequence. -/
def unlessTargetDiscards (consequence : Effect) : Effect :=
  let hero := PlayerRef.ownerOfSlot 0
  let discard := Effect.prim (.discardChoice hero .any (.const 1))
  .ifThen (.heroInGame hero)
    (.ifThen (.zoneEmpty hero .hand) consequence (.chooseOneL [consequence, discard] hero)) .nop

/-- Cheater's Charm can steal a token, boo, and threaten two damage during a six-power attack. -/
def SUP_068_Y : CardDef :=
  let damage := Effect.prim (.dealDamage .generic (.ownerOfSlot 0) (.const 2))
  let threaten : ModeSpec :=
    { label := some "Threaten damage at six attack power"
      targets := [{ kind := .hero }]
      body := .ifThen (.controlsAttackAtPower 6) (unlessTargetDiscards damage) .nop }
  let modes := charmModes (stealTokenMode ["Confidence", "Toughness"] "Steal a Confidence or Toughness token")
    (crowdMode .boo) threaten
  { WTR.draftCard SUP_068_Y_meta [] (some { modes }) with status := .full }

/-- Liar's Charm can steal a token, boo, and silence the chosen hero for this action phase. -/
def SUP_076_Y : CardDef :=
  let silence := Effect.grant (.hero (.ownerOfSlot 0)) .loseAllAbilities .thisActionPhase
  let threaten : ModeSpec :=
    { label := some "Silence a hero unless they discard"
      targets := [{ kind := .hero }]
      body := unlessTargetDiscards silence }
  let modes := charmModes (stealTokenMode ["Toughness", "Vigor"] "Steal a Toughness or Vigor token")
    (crowdMode .boo) threaten
  { WTR.draftCard SUP_076_Y_meta [] (some { modes }) with status := .full }



/-- Truth or Trickery reveals the top card only to the players independently inspecting it. -/
def SUP_077_Y : CardDef :=
  { WTR.draftCard SUP_077_Y_meta [
    .triggered .onDefend false none none {
      body := .may (.prim (.lookAtDeckTop .controller .chooseColorToGuess)) .nop } ]
    with status := .full }

/-- Bully Tactics offers to spend one, two, or three resources for the same number of intimidations. -/
def SUP_081_R : CardDef :=
  let modes := (List.range 3).map fun index =>
    let amount := index + 1
    let intimidations := List.replicate amount (Effect.prim (.intimidate .defendingHero))
    Effect.mayPayResources .controller amount (.seqL intimidations)
  { WTR.draftCard SUP_081_R_meta [
    .triggered .onAttackHero false none none { body := .chooseOneL (.nop :: modes) } ] with status := .full }

/-- Three controlled Auras strengthen this attack and enable its hit trigger. -/
def SUP_083_Y : CardDef :=
  let auras := Condition.controlledPermanentCountGe { subtypes := [.aura] } 3
  { WTR.draftCard SUP_083_Y_meta [
    .triggered .onAttackHero false none none { body := .prim (.intimidate .defendingHero) },
    .static_ (some (.and_ .sourceAttacking auras)) .self_ (.addPower (.const 3)),
    .triggered .onHitHero false none (some auras) {
      body := .prim (.banishedCardEffect (.destroyIntimidated .defendingHero)) } ] with status := .full }

/-- The Old Switcheroo swaps the next Clash reveals against its declared hero. -/
def SUP_087_B : CardDef :=
  { WTR.draftCard SUP_087_B_meta [
    .activated .instant false {} [{ cost := .discardSelf }] none false {
      targets := [{ kind := .hero }]
      body := .grant (.player (.ownerOfSlot 0)) .replaceNextClashReveals .thisTurn } ]
    with status := .full }

/-- Overturn the Results replaces a failed Clash after revealing it from its owner's deck. -/
def SUP_093_B : CardDef :=
  { WTR.draftCard SUP_093_B_meta [.static_ none .self_ .winOwnRevealedClashInstead]
    with status := .full }

/-- Being booed lets Cheap Shot keep its targeted damage effect at instant timing. -/
def SUP_094_Y : CardDef :=
  let damage := Effect.prim (.dealDamage .generic (.ownerOfSlot 0) (.const 2))
  let card := WTR.draftCard SUP_094_Y_meta [] (some {
    targets := [{ kind := .hero }], body := unlessTargetDiscards damage })
  { card with status := .full, front := { card.front with instantTiming := some (.afterCrowdResponse .boo) } }

/-- Smash with Big Rock prevents defense gains while cards defend it. -/
def SUP_133_Y : CardDef :=
  { WTR.draftCard SUP_133_Y_meta [.static_ none .self_ .forbidDefendersDefenseGain] with status := .full }

/-- Song of Sinew counts six-power reveals and then lets their owner order the same prefix. -/
def SUP_134_Y : CardDef :=
  let count : VarId := ⟨0⟩
  let effect := Effect.bindRevealTopCount .controller 4 WTR.power6Filter count (.seqL [
    .grant (.nextAttack .any) (.addPower (.varVal count)) .thisTurn,
    .prim (.orderDeckTop .controller 4) ])
  { WTR.draftCard SUP_134_Y_meta [] (some { body := effect }) with status := .full }

/-- Cutting Retort spends resources to destroy different named Auras and grows with actual destruction. -/
def SUP_215_R : CardDef :=
  let modes := (List.range 3).map fun index =>
    let amount := index + 1
    Effect.mayPayResources .controller amount (.prim (.destroyCards .defendingHero (.namedAuraTokensForAttack amount)))
  { WTR.draftCard SUP_215_R_meta [
    .triggered .onAttackHero false none none { body := .chooseOneL (.nop :: modes) } ] with status := .full }

/-- Overcrowded gains both properties based on the distinct Aura token names when its trigger resolves. -/
def SUP_216_B : CardDef :=
  let count : VarId := ⟨0⟩
  let reward : EffectDef := { body := .bindNumber count (.distinctArenaTokenNames .aura) (.seqL [
    .grant .self_ (.addPower (.varVal count)) .thisTurn,
    .grant .self_ (.addDefense (.varVal count)) .thisTurn ]) }
  { WTR.draftCard SUP_216_B_meta [
    .triggered .onAttack false none none reward,
    .triggered .onDefend false none none reward ] with status := .full }


/-- Kayo fixes the initial weapon capacity and can set a controlled attack action's base power. -/
def reviledKayo (base : CardDef) : CardDef :=
  WTR.draftCard base [
    .static_ none .self_ (.weaponZoneCapacity 1),
    .activated .instant false { resources := 4 } [{ cost := .tapSource }] none false {
      targets := [{ kind := .attackAction, controlledByDeclarer := true }]
      body := .grant (.obj (.slot 0)) (.setBasePower 6) .thisTurn },
    .triggered (.onCrowdResponse .boo) false none none {
      body := .prim (.createToken .controller TCC.TCC_107.id 1) } ]

/-- Kayo, Underhanded Cheat. -/
def SUP_063 : CardDef := { reviledKayo SUP_063_meta with status := .partial }

/-- Kayo, Strong-arm. -/
def SUP_064 : CardDef := { reviledKayo SUP_064_meta with status := .partial }

/-- Lyath halves controlled cards and can strengthen all defending actions for the turn. -/
def reviledLyath (base : CardDef) : CardDef :=
  WTR.draftCard base [
    .static_ none (.allMatching .controller .any) .halveBasePowerRoundedUp,
    .static_ none (.allMatching .controller .any) .halveBaseDefenseRoundedUp,
    .activated .instant false { resources := 2 } [{ cost := .tapSource }] none false {
      body := .seqL [
        .prim (.crowdRespond (.player .controller) .boo),
        .grant (.controlledDefenders .controller { types := [.action] }) (.addDefense (.const 1)) .thisTurn ] },
    .triggered (.onCrowdResponse .boo) false none none {
      body := .prim (.createToken .controller TCC.TCC_105.id 1) } ]

/-- Lyath Goldmane, Vile Savant. -/
def SUP_071 : CardDef := { reviledLyath SUP_071_meta with status := .partial }

/-- Lyath Goldmane. -/
def SUP_072 : CardDef := { reviledLyath SUP_072_meta with status := .partial }

/-- Kick the Hornet's Nest rewards only graveyard entries caused by an opposing effect. -/
def SUP_217_Y : CardDef :=
  { WTR.draftCard SUP_217_Y_meta [
    .triggered .onEnterGraveyardByOpponentEffect false none none {
      body := .seqL ([SUP_241.id, TCC.TCC_105.id, SUP_239.id, TCC.TCC_107.id].map fun token =>
        .prim (.createToken .controller token 1)) } ] with status := .partial }

/-- Mage Hunter Arrow provides one arcane shield from arsenal and hunts auras on a qualifying hit. -/
def SUP_257_R : CardDef :=
  let destroy := Effect.destroyPermanentChoice .controller { subtypes := [.aura] } true .nop .nop (some .defendingHero)
  { WTR.draftCard SUP_257_R_meta [
    .activated .instant false {} [{ cost := .destroySelf }] (some .sourceInFaceUpArsenal) false {
      body := .prim (.preventDamageOnce .controller (.const 3) (some .arcane)) },
    .triggered .onHitHero false none
      (some (.or_ (.activeDefenderSupertype (.class_ .runeblade)) (.activeDefenderSupertype (.class_ .wizard)))) {
      body := destroy } ] with status := .partial }

/-- Hit the Gas turns any chosen Hyper Drivers face down for action points and a possible draw. -/
def SUP_255_B : CardDef :=
  { WTR.draftCard SUP_255_B_meta [] (some {
      body := .prim (.concealPublicCards (.choose {
        scope := .banished .controller, filter := { nameIn := ["Hyper Driver"] }
        optional := true, unlimited := true, actionPointsAndDrawAt := some 3 })) })
    with status := .partial }

/-- Beat of the Ironsong chooses an ordered subset sized by the attacking Dawnblade's counters. -/
def SUP_251_B : CardDef :=
  let attack := ModScope.obj (.slot 0)
  let apply := fun modifier => Effect.grant attack modifier .thisChainLink
  let effects : List (String × Effect) := [
    ("+1 Power", apply (.addPower (.const 1))),
    ("Go again", apply (.grantKeyword .goAgain)),
    ("Prevent defense gains", apply .forbidDefendersDefenseGain),
    ("Unpreventable damage", apply .forbidDamagePrevention) ]
  let subsets := effects.foldr (fun effect lists => lists ++ lists.map (effect :: ·)) [[]]
  let modes : List ModeSpec := (subsets.filter (!·.isEmpty)).map fun options => {
    label := some (String.intercalate " · " (options.map Prod.fst))
    weaponPowerCounterModeCount := some options.length
    targets := [{ kind := .weaponAttack, filter := { nameIn := ["Dawnblade"] } }]
    body := .seqL (options.map Prod.snd) }
  { WTR.draftCard SUP_251_B_meta [] (some { modes }) with status := .partial }

/-- Hunter or Hunted? names a card, then rewards each matching banishment while it defends. -/
def SUP_245_B : CardDef :=
  { WTR.draftCard SUP_245_B_meta [
    .triggered .onDefend false none none { body := .seqL [
      .prim (.nameCardForChain none),
      .prim (.revealDeckTop (.banishNamedThenSearchAttacker 3)) ] },
    .triggered (.onCompleteDefendingBanishContract .chosenCardName) false none none {
      body := .prim (.createToken .controller DYN.DYN_244.id 1) } ] with status := .partial }

/-- Bait locks its controller's owned announcements and attacks with a paid delayed destruction. -/
def SUP_259 : CardDef :=
  { WTR.draftCard SUP_259_meta [
    .static_ none .self_ .forbidControllerOwnedAnnouncements,
    .activated .action false { actionPoints := 1 } [{ cost := .destroySelfOnAttackLinkResolution }] none false {
      body := .prim (.arenaAttack .aura) },
    .activated .attackReaction true {} [] (some .sourceAttacking) false {
      body := .seqL [
        .grant .sourceWeaponAttacks (.addPower (.const 1)) .thisChainLink,
        .grant .sourceWeaponAttacks (.grantKeyword .goAgain) .thisChainLink ] } ]
    with status := .partial }

/-- Take the Bait stacks a required deck search before creating Bait for an opponent. -/
def SUP_258_R : CardDef :=
  { WTR.draftCard SUP_258_R_meta [] (some { body := .seqL [
    .prim (.searchDeckToTop .controller .any (reveal := false)),
    .prim (.createTokenForChosenOpponent SUP_259.id) ] }) with status := .partial }

/-- Channel the Tranquil Domain targets another Aura on entry and at action phase start. -/
def SUP_263_Y : CardDef :=
  let bottom : EffectDef := {
    targets := [{ kind := .anyAura, excludeSource := true }]
    body := .prim (.moveCard (.slot 0) .deck .bottom false) }
  { WTR.draftCard SUP_263_Y_meta [
    .triggered .onEnterArena false none none bottom,
    .triggered .onStartOfActionPhase false none none bottom,
    ELE.channelMaintenance (.talent .earth) ] with status := .partial }

/-- Catch of the Day strengthens the next Arrow and doubles each Go Fish trigger this turn. -/
def SUP_268_B : CardDef :=
  let arrow : CardFilter := { subtypes := [.arrow] }
  { WTR.draftCard SUP_268_B_meta [] (some { body := .seqL [
    .grant (.nextAttack arrow) (.addPower (.const 2)) .thisTurn,
    .grant (.player .controller) .doubleGoFishTriggers .thisTurn ] }) with status := .partial }

/-- Painful Passage grants one of two modifiers only to the selected card actually banished. -/
def SUP_269_R : CardDef :=
  let effect : Effect := .banishChosen .controller .hand true .attackAction
    (.prim (.banishedCardEffect (.chooseExactAttackBonus 3))) .nop .attackAction
  { WTR.draftCard SUP_269_R_meta [] (some { body := effect }) with status := .partial }

/-- Light Up the Leaves hits any living target or establishes a named source's arcane shield. -/
def SUP_264_R : CardDef :=
  let earth : CardFilter := { supertypes := [.talent .earth] }
  { WTR.draftCard SUP_264_R_meta [
    .activated .instant false {} [{ cost := .discardSelf }, { cost := .discardChoice earth 1 }] none false {
      targets := [{ kind := .publicDamageSource }]
      body := .prim (.shieldDamageFromChosenSource .controller 6
        (kind := some .arcane) (declaredSource := some (.slot 0))) } ]
    (some { targets := [{ kind := .livingCard }], body := ROS.arcaneToLiving 6 }) with status := .partial }

/-- Gallow suppresses the other heroes' attack-hit abilities after the Watery Grave payment. -/
def SUP_267_Y : CardDef :=
  { WTR.draftCard SUP_267_Y_meta [
    .activated .action false { actionPoints := 1, resources := 1 } [{ cost := .tapSource }] none false {
      body := .prim .allyAttack },
    .activated .instant false {} [{ cost := .tapSource }, { cost := .discardChoice { keywords := [.wateryGrave] } 1 }]
      none false { body := .grant (.player .controller) .suppressOpponentsAttackHitTriggers .thisTurn } ]
    with status := .partial }

/-- Battlefield Beacon chooses up to three of each token mode at attack-trigger declaration. -/
def SUP_266_Y : CardDef :=
  let modes : List ModeSpec := [DTD.DTD_232.id, SUP_241.id, TCC.TCC_107.id].flatMap fun token =>
    List.replicate 3 { body := .prim (.createToken .controller token 1) }
  { WTR.draftCard SUP_266_Y_meta [
    .triggered .onAttack false none none {
      modes, triggerModeCount := some .ownSoulBanishmentsThisChain } ] with status := .partial }

/-- Logical cards introduced with Super Slam. -/
def supCards : List CardDef :=
  let overrides := [
  SUP_258_R, SUP_263_Y, SUP_264_R, SUP_266_Y, SUP_267_Y, SUP_268_B, SUP_269_R,
  SUP_063, SUP_064, SUP_071, SUP_072, SUP_217_Y, SUP_245_B, SUP_251_B, SUP_255_B, SUP_257_R, SUP_259,
  SUP_077_Y, SUP_081_R, SUP_083_Y, SUP_087_B, SUP_093_B, SUP_094_Y, SUP_133_Y, SUP_134_Y, SUP_215_R, SUP_216_B,
  SUP_007_Y, SUP_012_R, SUP_013_Y, SUP_021_R, SUP_026_Y, SUP_034_R, SUP_056_Y, SUP_066_B, SUP_068_Y, SUP_076_Y,
  SUP_001, SUP_002, SUP_009, SUP_010, SUP_033_R, SUP_082_Y, SUP_089_R, SUP_127_R, SUP_218_R, SUP_219_B,
  SUP_096_B, SUP_139_B, SUP_211, SUP_252_Y, SUP_253,
  SUP_265_Y,
  SUP_260_R,
  SUP_104_B, SUP_106_B,
  SUP_062_B, SUP_124_B,
  SUP_020_Y,
  SUP_198_R, SUP_199_Y, SUP_200_B,
  SUP_272,
  SUP_046_R, SUP_047_Y, SUP_048_B, SUP_164_R, SUP_165_Y, SUP_166_B,
  SUP_254_R,
  SUP_025_B, SUP_088_B, SUP_142_R, SUP_181_R, SUP_182_Y, SUP_183_B, SUP_185_R, SUP_207_B, SUP_208_B, SUP_209_B,
  SUP_015_B, SUP_030_Y, SUP_031_R, SUP_032_B, SUP_035_B, SUP_097_B, SUP_210_R,
  SUP_128_R, SUP_129_Y, SUP_170_Y, SUP_172_Y, SUP_173_Y, SUP_174_Y, SUP_192_Y, SUP_193_Y, SUP_194_Y, SUP_246_Y,
  SUP_005_R, SUP_014_B, SUP_018, SUP_019_Y, SUP_024_R, SUP_061_Y, SUP_080, SUP_123_Y,
  SUP_055_B, SUP_117_B,
  SUP_039_Y, SUP_110_R,
  SUP_006_B, SUP_017, SUP_079,
  SUP_069_B, SUP_085_Y,
  SUP_086_R, SUP_095_R,
  SUP_141_R, SUP_184_R,
  SUP_220_R,
  SUP_043_R, SUP_044_Y, SUP_045_B, SUP_161_R, SUP_162_Y, SUP_163_B,
  SUP_003, SUP_011, SUP_065, SUP_073, SUP_008_R, SUP_016_B, SUP_070_B, SUP_078_Y, SUP_105_B,
  SUP_131_B, SUP_132_B, SUP_146_R, SUP_147_Y, SUP_148_B, SUP_149_R, SUP_150_Y, SUP_151_B,
  SUP_233_R, SUP_234_Y, SUP_235_B,
  SUP_004_Y, SUP_022_R, SUP_084_B,
  SUP_023_Y,
  SUP_214, SUP_247, SUP_248, SUP_249, SUP_250, SUP_273, SUP_274, SUP_275, SUP_075_B,
    SUP_036_R, SUP_037_Y, SUP_038_B, SUP_098_R, SUP_099_Y, SUP_100_B,
    SUP_221_R, SUP_222_R, SUP_223_R, SUP_224_R, SUP_225_Y, SUP_226_B,
    SUP_000_B, SUP_027_R, SUP_028_Y, SUP_029_B, SUP_067_R, SUP_130_R, SUP_176_B, SUP_177_B,
    SUP_040_R, SUP_041_Y, SUP_042_B,
    SUP_049_R, SUP_050_Y, SUP_051_B,
    SUP_057_R, SUP_058_Y, SUP_059_B,
    SUP_090_R, SUP_091_Y, SUP_092_B,
    SUP_101_R, SUP_102_Y, SUP_103_B,
    SUP_114_R, SUP_115_Y, SUP_116_B,
    SUP_120_R, SUP_121_Y, SUP_122_B,
    SUP_236_R, SUP_237_Y, SUP_238_B,
  SUP_052_R, SUP_053_Y, SUP_054_B,
  SUP_111_R, SUP_112_Y, SUP_113_B,
  SUP_152_R, SUP_153_Y, SUP_154_B,
  SUP_189_R, SUP_190_Y, SUP_191_B,
  SUP_167_R, SUP_168, SUP_169, SUP_178_R, SUP_179_Y, SUP_180_B, SUP_239,
    SUP_060_B, SUP_241,
    SUP_119_R, SUP_135_R, SUP_136_Y, SUP_137_B, SUP_138_R,
    SUP_074_R, SUP_171_R, SUP_175_R, SUP_195_R, SUP_196_Y, SUP_197_B,
    SUP_201_R, SUP_202_Y, SUP_203_B, SUP_204_R, SUP_205_Y, SUP_206_B,
    SUP_107_R, SUP_108_Y, SUP_109_B,
    SUP_125, SUP_126, SUP_143_R, SUP_144_Y, SUP_145_B, SUP_158_R, SUP_159_Y, SUP_160_B,
    SUP_155_R, SUP_156_Y, SUP_157_B, SUP_212, SUP_213, SUP_118_R, SUP_140_Y, SUP_186_R, SUP_187_Y, SUP_188_B]
  Meta.allMeta.map fun base => (overrides.find? (fun card => card.id == base.id)).getD base

end FabCards.SUP

end

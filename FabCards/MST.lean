module

public import FabCards.MST.Meta
public import FabCards.WTR
public import FabCards.UPR
public import FabCards.TCC
public import FabCards.MON
public import FabCards.DTD
public import FabCards.EVO

@[expose] public section

namespace FabCards.MST

open Fab FabCards.MST.Meta

/-- Mistcloak Gully weakens the first incoming attack and checks all three blue-card activities. -/
def MST_000 : CardDef :=
  let base := { MST_000_meta with front := { MST_000_meta.front with cost := some {} } }
  let pitched := Condition.pitchedMatchingThisTurn { color := some .blue }
  let played := Condition.playedColorThisTurn .blue
  let defended := Condition.defendedColorThisTurn .blue
  let allBlue := Condition.and_ pitched (.and_ played defended)
  let anyBlue := Condition.or_ pitched (.or_ played defended)
  { WTR.draftCard base [
      .static_ none .self_ (.firstAttackTargetingControllerPower (-1)),
      .triggered .onEachEndPhase false none none {
        body := .ifThen allBlue (.prim .transcendSelf)
          (.ifThen anyBlue .nop (.prim (.destroy .self_))) } ]
    with status := .full }

/-- Tide has two additional power after its controller has transcended this turn. -/
def MST_082_B : CardDef := { WTR.draftCard MST_082_B_meta [
    .static_ (some .transcendedThisTurn) .self_ (.addPower (.const 2))] with status := .full }

/-- Wind gets Go Again after its controller has transcended this turn. -/
def MST_083_B : CardDef := { WTR.draftCard MST_083_B_meta [
    .static_ (some .transcendedThisTurn) .self_ (.grantKeyword .goAgain)] with status := .full }

/-- Enable the printed power bonus after a different blue card has been played. -/
def anotherBlue (base : CardDef) : CardDef :=
  WTR.draftCard base [.static_ (some (.playedOtherColorThisTurn .blue)) .self_ (.addPower (.const 2))]

/-- Droplet. -/
def MST_087_B : CardDef := { anotherBlue MST_087_B_meta with status := .full }

/-- Rising Tide. -/
def MST_088_B : CardDef := { anotherBlue MST_088_B_meta with status := .full }

/-- Spillover. -/
def MST_089_B : CardDef := { anotherBlue MST_089_B_meta with status := .full }

/-- Tidal Surge. -/
def MST_090_B : CardDef := { anotherBlue MST_090_B_meta with status := .full }

/-- The next blue attack draws a card on its attack trigger. -/
def MST_092_B : CardDef :=
  let blue : CardFilter := { color := some .blue }
  { WTR.draftCard MST_092_B_meta [] (some {
      body := .grant (.nextAttack blue)
        (.grantTrigger .onAttack none (.prim (.draw .controller (.const 1)))) .thisTurn }) with status := .full }

/-- The next blue attack gets two additional power. -/
def MST_093_B : CardDef := { WTR.draftCard MST_093_B_meta [] (some {
    body := .grant (.nextAttack { color := some .blue }) (.addPower (.const 2)) .thisTurn }) with status := .full }

/-- Perform the printed effect before checking whether a different blue card was played. -/
def withTranscend (base : CardDef) (effect : Effect) : CardDef :=
  WTR.draftCard base [] (some { body := .seqL [effect,
    .ifThen (.playedOtherColorThisTurn .blue) (.prim .transcendSelf) .nop] })

/-- Bind a required public target and check Transcend after its effect resolves. -/
def targetedTranscend (base : CardDef) (target : TargetSpec) (body : Effect) : CardDef :=
  let card := withTranscend base body
  { card with front := { card.front with playEffect := card.front.playEffect.map fun effect =>
      { effect with targets := [target], requiresValidObjectTarget := true } } }

/-- A Drop in the Ocean weakens the declared attack and can transcend. -/
def MST_095_B : CardDef :=
  { targetedTranscend MST_095_B_meta { kind := .attackOnChainOrQueue }
      (.grant (.obj (.slot 0)) (.addPower (.const (-1))) .thisChainLink) with status := .full }

/-- Homage to Ancestors gains one life, then transcends if its printed condition is met. -/
def MST_096_B : CardDef := { withTranscend MST_096_B_meta
    (.prim (.gainLife .controller (.const 1))) with status := .full }

/-- Pass Over banishes the declared card from an opponent's graveyard. -/
def MST_097_B : CardDef :=
  { targetedTranscend MST_097_B_meta { kind := .cardInZone .opposingHero .graveyard }
      (.prim (.banish (.slot 0) false)) with status := .full }

/-- Path Well Traveled gives the declared attack Go Again and can transcend. -/
def MST_098_B : CardDef :=
  { targetedTranscend MST_098_B_meta { kind := .attackOnChainOrQueue }
      (.grant (.obj (.slot 0)) (.grantKeyword .goAgain) .thisChainLink) with status := .full }

/-- Preserve Tradition moves the declared action card to the bottom of its owner's deck. -/
def MST_099_B : CardDef :=
  { targetedTranscend MST_099_B_meta { kind := .cardInZone .controller .graveyard, filter := { types := [.action] } }
      (.prim (.moveCard (.slot 0) .deck .bottom true)) with status := .full }

/-- Rising Sun, Setting Moon draws and returns a hand card before checking Transcend. -/
def MST_100_B : CardDef := { withTranscend MST_100_B_meta (Effect.seqL [
    .prim (.draw .controller (.const 1)), .prim (.putHandOnDeck .controller .bottom) ]) with status := .full }

/-- Stir the Pot shuffles the deck before checking Transcend. -/
def MST_101_B : CardDef := { withTranscend MST_101_B_meta
    (.prim (.shuffleZone .controller .deck)) with status := .full }

/-- The Grain that Tips the Scale strengthens the declared attack and can transcend. -/
def MST_102_B : CardDef :=
  { targetedTranscend MST_102_B_meta { kind := .attackOnChainOrQueue }
      (.grant (.obj (.slot 0)) (.addPower (.const 1)) .thisChainLink) with status := .full }

/-- Untamed, red, buffs the next Crouching Tiger on the same combat chain. -/
def MST_185_R : CardDef := { TCC.growl MST_185_R_meta with status := .full }

/-- Untamed, yellow, buffs the next Crouching Tiger on the same combat chain. -/
def MST_186_Y : CardDef := { TCC.growl MST_186_Y_meta with status := .full }

/-- Untamed, blue, buffs the next Crouching Tiger on the same combat chain. -/
def MST_187_B : CardDef := { TCC.growl MST_187_B_meta with status := .full }

/-- Water the Seeds grants a power bonus to the next low-base-power attack on this chain. -/
def waterSeeds (base : CardDef) : CardDef :=
  WTR.draftCard base [.triggered .onAttack false none none {
    body := .grant (.nextAttack { maxPower := some 1 }) (.addPower (.const 1)) .thisCombatChain }]

/-- Water the Seeds, red. -/
def MST_212_R : CardDef := { waterSeeds MST_212_R_meta with status := .full }

/-- Water the Seeds, yellow. -/
def MST_213_Y : CardDef := { waterSeeds MST_213_Y_meta with status := .full }

/-- Water the Seeds, blue. -/
def MST_214_B : CardDef := { waterSeeds MST_214_B_meta with status := .full }

/-- Evasive Leap, red, is a defense reaction with no additional effect. -/
def MST_218_R : CardDef := { MST_218_R_meta with status := .full }

/-- Evasive Leap, yellow, is a defense reaction with no additional effect. -/
def MST_219_Y : CardDef := { MST_219_Y_meta with status := .full }

/-- Evasive Leap, blue, is a defense reaction with no additional effect. -/
def MST_220_B : CardDef := { MST_220_B_meta with status := .full }

/-- Both checks include the source aura already in the arena. -/
def anotherIllusionistAura : Condition :=
  .zoneCountGe .controller .arena { subtypes := [.aura], supertypes := [.class_ .illusionist] } 2

/-- Sigil of Solitude clears itself while another Illusionist aura is present. -/
def sigilOfSolitude (base : CardDef) : CardDef :=
  WTR.draftCard base [.triggered .onStartOfTurn false none (some anotherIllusionistAura) {
    body := .ifThen anotherIllusionistAura (.prim (.destroy .self_)) .nop }]

/-- Solitary Companion creates a Spectral Shield while it is the only such aura. -/
def solitaryCompanion (base : CardDef) : CardDef :=
  let solitary := Condition.not_ anotherIllusionistAura
  WTR.draftCard base [.triggered .onEnterArena false none (some solitary) {
    body := .ifThen solitary (.prim (.createToken .controller MON.MON_104.id 1)) .nop }]

/-- Sigil of Solitude, red. -/
def MST_143_R : CardDef := { sigilOfSolitude MST_143_R_meta with status := .full }

/-- Sigil of Solitude, yellow. -/
def MST_144_Y : CardDef := { sigilOfSolitude MST_144_Y_meta with status := .full }

/-- Sigil of Solitude, blue. -/
def MST_145_B : CardDef := { sigilOfSolitude MST_145_B_meta with status := .full }

/-- Add power counters when the entry trigger resolves without another Illusionist aura. -/
def singleMindedDetermination (base : CardDef) (count : Nat) : CardDef :=
  let aura : CardFilter := { subtypes := [.aura], supertypes := [.class_ .illusionist] }
  WTR.draftCard base [.triggered .onEnterArena false none none {
    body := .ifThen (.controlsOtherPermanent aura) .nop
      (.prim (.addCounter .self_ .plusOnePower (.const (Int.ofNat count)))) }]

/-- Single Minded Determination, red. -/
def MST_146_R : CardDef := { singleMindedDetermination MST_146_R_meta 3 with status := .full }

/-- Single Minded Determination, yellow. -/
def MST_147_Y : CardDef := { singleMindedDetermination MST_147_Y_meta 2 with status := .full }

/-- Single Minded Determination, blue. -/
def MST_148_B : CardDef := { singleMindedDetermination MST_148_B_meta 1 with status := .full }

/-- Solitary Companion, red. -/
def MST_149_R : CardDef := { solitaryCompanion MST_149_R_meta with status := .full }

/-- Solitary Companion, yellow. -/
def MST_150_Y : CardDef := { solitaryCompanion MST_150_Y_meta with status := .full }

/-- Solitary Companion, blue. -/
def MST_151_B : CardDef := { solitaryCompanion MST_151_B_meta with status := .full }


/-- First Tenet of Chi: Wind grants Go Again to the next blue action card played this turn. -/
def MST_094_B : CardDef :=
  { WTR.draftCard MST_094_B_meta [] (some {
      body := .grant (.nextCardPlayed { types := [.action], color := some .blue }) (.grantKeyword .goAgain) .thisTurn })
    with status := .full }

/-- The controller may put a hand card on the bottom of their deck for the specified reward. -/
def emissaryExchange (base : CardDef) (reward : Effect) : CardDef :=
  let exchange := Effect.may (.prim (.putHandOnDeck .controller .bottom)) reward
  WTR.draftCard base [.triggered .onAttack false none none {
    body := .ifThen (.zoneEmpty .controller .hand) .nop exchange }]

/-- Emissary of Moon exchanges a chosen card from hand for a draw. -/
def MST_197_R : CardDef :=
  { emissaryExchange MST_197_R_meta (.prim (.draw .controller (.const 1))) with status := .full }

/-- Emissary of Tides exchanges a chosen card from hand for two attack power. -/
def MST_198_R : CardDef :=
  { emissaryExchange MST_198_R_meta (.grant .self_ (.addPower (.const 2)) .thisChainLink) with status := .full }

/-- Emissary of Wind exchanges a chosen card from hand for Go Again on the attack. -/
def MST_199_R : CardDef :=
  { emissaryExchange MST_199_R_meta (.grant .self_ (.grantKeyword .goAgain) .thisChainLink) with status := .full }

/-- Battlefront Bastion prevents one damage if it was added as the only defender in the event. -/
def battlefrontBastion (base : CardDef) : CardDef :=
  WTR.draftCard base [.triggered .onDefendAlone false none none {
    body := .prim (.preventNextDamage .controller (.const 1) .thisTurn) }]

/-- Battlefront Bastion, red. -/
def MST_203_R : CardDef := { battlefrontBastion MST_203_R_meta with status := .full }

/-- Battlefront Bastion, yellow. -/
def MST_204_Y : CardDef := { battlefrontBastion MST_204_Y_meta with status := .full }

/-- Battlefront Bastion, blue. -/
def MST_205_B : CardDef := { battlefrontBastion MST_205_B_meta with status := .full }

/-- A paid attack reaction enables both printed combat modifications. -/
def pickToPieces (base : CardDef) : CardDef :=
  let used := some Condition.attackReactionUsedOnLink
  WTR.draftCard base [.static_ used .self_ (.addPower (.const 1)),
    .static_ used .self_ .forbidDamagePrevention]

/-- Pick to Pieces, red. -/
def MST_127_R : CardDef := { pickToPieces MST_127_R_meta with status := .full }

/-- Pick to Pieces, yellow. -/
def MST_128_Y : CardDef := { pickToPieces MST_128_Y_meta with status := .full }

/-- Pick to Pieces, blue. -/
def MST_129_B : CardDef := { pickToPieces MST_129_B_meta with status := .full }

/-- Shadowrealm Horror scales with the high-power cards paid to play it. -/
def MST_236_R : CardDef :=
  let strong : CardFilter := { minPower := some 6 }
  { WTR.draftCard MST_236_R_meta [
      .static_ (some (.banishedForPlayMatches strong 1)) .self_ (.addPower (.const 1)),
      .static_ (some (.banishedForPlayMatches strong 2)) .self_ (.grantKeyword .goAgain) ]
    (some {
      extraCosts := [{ cost := .banishRandom 3 }]
      orderRandomBanishCost := true
      playOnePaidBanishment := some (strong, 3) })
    with status := .full }

/-- Aim strengthens Murky Water, and its hit may load one of three newly banished traps. -/
def MST_233_R : CardDef :=
  let aimed := Condition.not_ (.sourceCounterLt .aim 1)
  let trap : CardFilter := { subtypes := [.trap], minCost := some 0 }
  { WTR.draftCard MST_233_R_meta [
      .static_ (some aimed) .self_ (.addPower (.const 1)),
      .static_ (some aimed) .self_ (.grantKeyword .dominate),
      .triggered .onHit false none none {
        body := .prim (.privateCardMove (.banishForRandomArsenal trap 3)) }]
    with status := .full }

/-- Kindle amplifies the controller's next arcane event and draws if their hand is empty. -/
def MST_234_R : CardDef :=
  { WTR.draftCard MST_234_R_meta [] (some { body := .seqL [
    .prim (.amp .controller 1),
    .ifThen (.zoneEmpty .controller .hand) (.prim (.draw .controller (.const 1))) .nop ] })
    with status := .full }

/-- Stride of Reprisal creates a Tiger when it defends. -/
def MST_050 : CardDef :=
  { WTR.draftCard MST_050_meta [.triggered .onDefend false none none { body := DYN.createTiger 1 .hand }]
    with status := .full }

/-- The controller has pitched at least one blue card this turn. -/
def pitchedBlue : Condition := .pitchedMatchingThisTurn { color := some .blue }

/-- On attack, an earlier blue pitch enables a Tiger. -/
def tigerAfterBluePitch (base : CardDef) : CardDef :=
  WTR.draftCard base [.triggered .onAttack false none (some pitchedBlue) { body := DYN.createTiger 1 .hand }]

/-- Grant increased power to the next Tiger and create one when a blue card was pitched. -/
def tigerFormIncantation (base : CardDef) (power : Int) : CardDef :=
  let filter : CardFilter := { nameIn := ["Crouching Tiger"] }
  WTR.draftCard base [] (some { body := .seqL [
    .grant (.nextCardPlayed filter) (.addPower (.const power)) .thisTurn,
    .ifThen pitchedBlue (DYN.createTiger 1 .hand) .nop ] })

/-- Companion of the Claw, red. -/
def MST_057_R : CardDef := { tigerAfterBluePitch MST_057_R_meta with status := .full }

/-- Companion of the Claw, yellow. -/
def MST_058_Y : CardDef := { tigerAfterBluePitch MST_058_Y_meta with status := .full }

/-- Companion of the Claw, blue. -/
def MST_059_B : CardDef := { tigerAfterBluePitch MST_059_B_meta with status := .full }

/-- Harmony of the Hunt, red. -/
def MST_060_R : CardDef := { tigerAfterBluePitch MST_060_R_meta with status := .full }

/-- Harmony of the Hunt, yellow. -/
def MST_061_Y : CardDef := { tigerAfterBluePitch MST_061_Y_meta with status := .full }

/-- Harmony of the Hunt, blue. -/
def MST_062_B : CardDef := { tigerAfterBluePitch MST_062_B_meta with status := .full }

/-- Tiger Form Incantation, red. -/
def MST_063_R : CardDef := { tigerFormIncantation MST_063_R_meta 3 with status := .full }

/-- Tiger Form Incantation, yellow. -/
def MST_064_Y : CardDef := { tigerFormIncantation MST_064_Y_meta 2 with status := .full }

/-- Tiger Form Incantation, blue. -/
def MST_065_B : CardDef := { tigerFormIncantation MST_065_B_meta 1 with status := .full }

/-- Follow an attack action of the given color with Go Again and a playable Tiger. -/
def aspectOfTiger (base : CardDef) (color : ColorStrip) : CardDef :=
  WTR.draftCard base [
    .triggered .onAttack false none (some (.precedingAttackActionColor color)) { body := .seqL [
      .grant .self_ (.grantKeyword .goAgain) .thisChainLink,
      DYN.createTiger 1 (.banished .thisTurn) ] }]

/-- Aspect of Tiger: Body follows a red attack action. -/
def MST_164_R : CardDef := { aspectOfTiger MST_164_R_meta .red with status := .full }

/-- Aspect of Tiger: Soul follows a yellow attack action. -/
def MST_165_Y : CardDef := { aspectOfTiger MST_165_Y_meta .yellow with status := .full }

/-- Aspect of Tiger: Mind follows a blue attack action. -/
def MST_166_B : CardDef := { aspectOfTiger MST_166_B_meta .blue with status := .full }

/-- Create one playable Tiger when the attack hits. -/
def bitingBreeze (base : CardDef) : CardDef := WTR.draftCard base [
  .triggered .onHit false none none { body := DYN.createTiger 1 (.banished .thisTurn) }]

/-- When this attacks directly after a Tiger, grant Go Again and create another. -/
def breedAnger (base : CardDef) : CardDef := WTR.draftCard base [
  .triggered .onAttack false none (some (.prevChainLinkNamed "Crouching Tiger")) { body := .seqL [
    .grant .self_ (.grantKeyword .goAgain) .thisChainLink,
    DYN.createTiger 1 (.banished .thisTurn) ] }]

/-- Biting Breeze, red. -/
def MST_173_R : CardDef := { bitingBreeze MST_173_R_meta with status := .full }

/-- Biting Breeze, yellow. -/
def MST_174_Y : CardDef := { bitingBreeze MST_174_Y_meta with status := .full }

/-- Biting Breeze, blue. -/
def MST_175_B : CardDef := { bitingBreeze MST_175_B_meta with status := .full }

/-- Breed Anger, red. -/
def MST_176_R : CardDef := { breedAnger MST_176_R_meta with status := .full }

/-- Breed Anger, yellow. -/
def MST_177_Y : CardDef := { breedAnger MST_177_Y_meta with status := .full }

/-- Breed Anger, blue. -/
def MST_178_B : CardDef := { breedAnger MST_178_B_meta with status := .full }

/-- Give each color an independent bonus for the next attack of that color. -/
def MST_193_Y : CardDef :=
  let bonus (color : ColorStrip) (power : Int) : Effect :=
    .grant (.nextAttack { color := some color }) (.addPower (.const power)) .thisTurn
  { WTR.draftCard MST_193_Y_meta [] (some { body := .seqL [
    bonus .red 1, bonus .yellow 2, bonus .blue 3 ] }) with status := .full }

/-- Blanch, red. -/
def MST_194_R : CardDef := { UPR.ownedPropertyHitAttack MST_194_R_meta .color with status := .full }

/-- Blanch, yellow. -/
def MST_195_Y : CardDef := { UPR.ownedPropertyHitAttack MST_195_Y_meta .color with status := .full }

/-- Blanch, blue. -/
def MST_196_B : CardDef := { UPR.ownedPropertyHitAttack MST_196_B_meta .color with status := .full }

/-- Reward matching cards banished by this attack, including its own hero-hit ability. -/
def desireAttack (base : CardDef) (filters : List CardFilter) (reward : Effect) : CardDef :=
  WTR.draftCard base [
    .triggered .onHitHero false none none { body := .prim (.banishTopDeck .defendingHero 1 false) },
    .triggered (.onThisBanishesCard filters) false none none { body := reward } ]

/-- Art of Desire draws one card and gains life for its corresponding color. -/
def coloredDesire (base : CardDef) (color : ColorStrip) : CardDef :=
  desireAttack base [{ color := some color }] (.seqL [
    .prim (.draw .controller (.const 1)), .prim (.gainLife .controller (.const 1)) ])

/-- Art of Desire: Body. -/
def MST_106_R : CardDef := { coloredDesire MST_106_R_meta .red with status := .full }

/-- Art of Desire: Soul. -/
def MST_107_Y : CardDef := { coloredDesire MST_107_Y_meta .yellow with status := .full }

/-- Art of Desire: Mind. -/
def MST_108_B : CardDef := { coloredDesire MST_108_B_meta .blue with status := .full }

/-- Desires of Flesh, red. -/
def MST_118_R : CardDef :=
  { desireAttack MST_118_R_meta [.attackAction] (.prim (.gainLife .controller (.const 1)))
    with status := .full }

/-- Desires of Flesh, yellow. -/
def MST_119_Y : CardDef :=
  { desireAttack MST_119_Y_meta [.attackAction] (.prim (.gainLife .controller (.const 1)))
    with status := .full }

/-- Desires of Flesh, blue. -/
def MST_120_B : CardDef :=
  { desireAttack MST_120_B_meta [.attackAction] (.prim (.gainLife .controller (.const 1)))
    with status := .full }

/-- Impulsive Desire, red. -/
def MST_121_R : CardDef :=
  { desireAttack MST_121_R_meta [{ types := [.attackReaction] }, { types := [.defenseReaction] }, { types := [.instant] }] (.prim (.gainLife .controller (.const 1)))
    with status := .full }

/-- Impulsive Desire, yellow. -/
def MST_122_Y : CardDef :=
  { desireAttack MST_122_Y_meta [{ types := [.attackReaction] }, { types := [.defenseReaction] }, { types := [.instant] }] (.prim (.gainLife .controller (.const 1)))
    with status := .full }

/-- Impulsive Desire, blue. -/
def MST_123_B : CardDef :=
  { desireAttack MST_123_B_meta [{ types := [.attackReaction] }, { types := [.defenseReaction] }, { types := [.instant] }] (.prim (.gainLife .controller (.const 1)))
    with status := .full }

/-- Mind's Desire, red. -/
def MST_124_R : CardDef :=
  { desireAttack MST_124_R_meta [{ types := [.action], excludeSubtypes := [.attack] }] (.prim (.gainLife .controller (.const 1)))
    with status := .full }

/-- Mind's Desire, yellow. -/
def MST_125_Y : CardDef :=
  { desireAttack MST_125_Y_meta [{ types := [.action], excludeSubtypes := [.attack] }] (.prim (.gainLife .controller (.const 1)))
    with status := .full }

/-- Mind's Desire, blue. -/
def MST_126_B : CardDef :=
  { desireAttack MST_126_B_meta [{ types := [.action], excludeSubtypes := [.attack] }] (.prim (.gainLife .controller (.const 1)))
    with status := .full }

/-- Choose the stronger Chakra effect once its controller has transcended. -/
def chakraEffect (withoutTranscend withTranscend : Effect) : Effect :=
  .ifThen .transcendedThisTurn withTranscend withoutTranscend

/-- Strengthen the targeted Assassin or Mystic attack action on this link. -/
def tideChakra (base : CardDef) (amount : Nat) : CardDef :=
  let filter : CardFilter := { anySupertypes := [.class_ .assassin, .talent .mystic] }
  let buff (power : Nat) := Effect.grant (.obj (.slot 0)) (.addPower (.const power)) .thisChainLink
  WTR.draftCard base [] (some {
    targets := [{ kind := .attackAction, filter }]
    body := chakraEffect (buff amount) (buff (amount + 2)) })

/-- Prevent a fixed amount of damage from the next event that would damage the hero. -/
def moonChakra (base : CardDef) (amount : Nat) : CardDef :=
  let shield (damage : Nat) := Effect.prim (.preventDamageOnce .controller (.const damage))
  WTR.draftCard base [] (some { body := chakraEffect (shield amount) (shield (amount + 2)) })

/-- Increase the power of the next Crouching Tiger the controller plays this turn. -/
def windChakra (base : CardDef) (amount : Nat) : CardDef :=
  let filter := { CardFilter.attackAction with nameIn := ["Crouching Tiger"] }
  let buff (power : Nat) := Effect.grant (.nextCardPlayed filter) (.addPower (.const power)) .thisTurn
  WTR.draftCard base [] (some { body := chakraEffect (buff amount) (buff (amount + 2)) })

/-- Tide Chakra, red. -/
def MST_011_R : CardDef := { tideChakra MST_011_R_meta 3 with status := .full }

/-- Tide Chakra, yellow. -/
def MST_012_Y : CardDef := { tideChakra MST_012_Y_meta 2 with status := .full }

/-- Tide Chakra, blue. -/
def MST_013_B : CardDef := { tideChakra MST_013_B_meta 1 with status := .full }

/-- Moon Chakra, red. -/
def MST_034_R : CardDef := { moonChakra MST_034_R_meta 3 with status := .full }

/-- Moon Chakra, yellow. -/
def MST_035_Y : CardDef := { moonChakra MST_035_Y_meta 2 with status := .full }

/-- Moon Chakra, blue. -/
def MST_036_B : CardDef := { moonChakra MST_036_B_meta 1 with status := .full }

/-- Wind Chakra, red. -/
def MST_054_R : CardDef := { windChakra MST_054_R_meta 3 with status := .full }

/-- Wind Chakra, yellow. -/
def MST_055_Y : CardDef := { windChakra MST_055_Y_meta 2 with status := .full }

/-- Wind Chakra, blue. -/
def MST_056_B : CardDef := { windChakra MST_056_B_meta 1 with status := .full }

/-- Fang Strike lends an attack action card one power until the link resolves. -/
def MST_023 : CardDef :=
  { WTR.draftCard MST_023_meta [] (some {
      targets := [{ kind := .attackAction }]
      body := .grant (.obj (.slot 0)) (.addPower (.const 1)) .thisChainLink }) with status := .full }

/-- Slither grants Go Again to the targeted attack action on this link. -/
def MST_024 : CardDef :=
  { WTR.draftCard MST_024_meta [] (some {
      targets := [{ kind := .attackAction }]
      body := .grant (.obj (.slot 0)) (.grantKeyword .goAgain) .thisChainLink }) with status := .full }

/-- Second Tenet of Chi: Moon draws at link resolution after its controller transcended. -/
def MST_081_B : CardDef :=
  { WTR.draftCard MST_081_B_meta [.triggered .onChainLinkResolves false none (some .transcendedThisTurn) {
      body := .prim (.draw .controller (.const 1)) }] with status := .full }

/-- Strengthen an Assassin or Mystic attack and reward the earlier pitch of a blue card. -/
def pitchReaction (base : CardDef) (power : Nat) (reward : CardId) : CardDef :=
  let filter : CardFilter := { CardFilter.attackAction with anySupertypes := [.class_ .assassin, .talent .mystic] }
  WTR.draftCard base [] (some {
    targets := [{ kind := .attackAction, filter }]
    body := .seqL [
      .grant (.obj (.slot 0)) (.addPower (.const power)) .thisChainLink,
      .ifThen pitchedBlue (.prim (.createCard .controller reward (.const 1) .hand)) .nop ] })

/-- The blue cards pitched this turn are used even if they later leave the pitch zone. -/
def bluePitchCount : NumExpr := .pitchedMatchingCountThisTurn { color := some .blue }

/-- Deep Blue Sea gains power equal to the controller's blue pitch count. -/
def MST_084_B : CardDef :=
  { WTR.draftCard MST_084_B_meta [.static_ none .self_ (.addPower bluePitchCount)] with status := .full }

/-- Wide Blue Yonder gives the declared attack power based on this hero's blue pitches. -/
def MST_085_B : CardDef :=
  { WTR.draftCard MST_085_B_meta [] (some {
      targets := [{ kind := .attackOnChainOrQueue }]
      body := .grant (.obj (.slot 0)) (.addPower bluePitchCount) .thisChainLink })
    with status := .full }

/-- Big Blue Sky gains defense equal to the controller's blue pitch count. -/
def MST_086_B : CardDef :=
  { WTR.draftCard MST_086_B_meta [.static_ none .self_ (.addDefense bluePitchCount)] with status := .full }

/-- Three Visits recalculates Ward from the controller's blue pitch count. -/
def MST_033_R : CardDef :=
  let card := WTR.draftCard MST_033_R_meta [
    .static_ none .self_ (.wardByPitchCount { color := some .blue } 3)]
  { card with front := { card.front with keywords := card.front.keywords.filter (· != .wardVariable) }
              status := .full }

/-- Waxing Specter checks for a blue pitch as it enters the arena. -/
def waxingSpecter (base : CardDef) : CardDef :=
  WTR.draftCard base [.static_ none .self_ (.entersWithPitchCounter { color := some .blue } .plusOnePower)]

/-- Waxing Specter, red. -/
def MST_043_R : CardDef := { waxingSpecter MST_043_R_meta with status := .full }

/-- Waxing Specter, yellow. -/
def MST_044_Y : CardDef := { waxingSpecter MST_044_Y_meta with status := .full }

/-- Waxing Specter, blue. -/
def MST_045_B : CardDef := { waxingSpecter MST_045_B_meta with status := .full }

/-- Haze Shelter uses exactly one Ward value according to the controller's pitch history. -/
def hazeShelter (base : CardDef) (power : Nat) : CardDef :=
  let card := WTR.draftCard base [
    .static_ (some pitchedBlue) .self_ (.grantKeyword (.ward power)),
    .static_ (some (.not_ pitchedBlue)) .self_ (.grantKeyword (.ward 1)) ]
  { card with front := { card.front with keywords := card.front.keywords.filter (· != .wardVariable) } }

/-- Waning Vengeance creates a Spectral Shield on departure if a blue card was pitched. -/
def waningVengeance (base : CardDef) : CardDef :=
  WTR.draftCard base [.triggered .onLeaveArena false none (some pitchedBlue) {
    body := .prim (.createToken .controller MON.MON_104.id 1) }]

/-- Hiss, red. -/
def MST_014_R : CardDef := { pitchReaction MST_014_R_meta 3 MST_024.id with status := .full }

/-- Hiss, yellow. -/
def MST_015_Y : CardDef := { pitchReaction MST_015_Y_meta 2 MST_024.id with status := .full }

/-- Hiss, blue. -/
def MST_016_B : CardDef := { pitchReaction MST_016_B_meta 1 MST_024.id with status := .full }

/-- Venomous Bite, red. -/
def MST_020_R : CardDef := { pitchReaction MST_020_R_meta 3 MST_023.id with status := .full }

/-- Venomous Bite, yellow. -/
def MST_021_Y : CardDef := { pitchReaction MST_021_Y_meta 2 MST_023.id with status := .full }

/-- Venomous Bite, blue. -/
def MST_022_B : CardDef := { pitchReaction MST_022_B_meta 1 MST_023.id with status := .full }

/-- Haze Shelter, red. -/
def MST_037_R : CardDef := { hazeShelter MST_037_R_meta 4 with status := .full }

/-- Haze Shelter, yellow. -/
def MST_038_Y : CardDef := { hazeShelter MST_038_Y_meta 3 with status := .full }

/-- Haze Shelter, blue. -/
def MST_039_B : CardDef := { hazeShelter MST_039_B_meta 2 with status := .full }

/-- Waning Vengeance, red. -/
def MST_040_R : CardDef := { waningVengeance MST_040_R_meta with status := .full }

/-- Waning Vengeance, yellow. -/
def MST_041_Y : CardDef := { waningVengeance MST_041_Y_meta with status := .full }

/-- Waning Vengeance, blue. -/
def MST_042_B : CardDef := { waningVengeance MST_042_B_meta with status := .full }

/-- On a hero hit, choose a face-down card to privately inspect without revealing it. -/
def factFinding (base : CardDef) : CardDef :=
  WTR.draftCard base [.triggered .onHitHero false none none {
    body := .prim (.lookAtPrivateEquipmentOrArsenal .defendingHero) }]

/-- Fact-Finding Mission, red. -/
def MST_206_R : CardDef := { factFinding MST_206_R_meta with status := .full }

/-- Fact-Finding Mission, yellow. -/
def MST_207_Y : CardDef := { factFinding MST_207_Y_meta with status := .full }

/-- Fact-Finding Mission, blue. -/
def MST_208_B : CardDef := { factFinding MST_208_B_meta with status := .full }

/-- Beckoning Mistblade has Go Again and rewards its next blue attack after a hit. -/
def MST_003 : CardDef :=
  let blue : ModScope := .nextAttack { color := some .blue }
  { WTR.draftCard MST_003_meta [
      WTR.weaponAttackAbility 2,
      .static_ none .self_ (.grantKeyword .goAgain),
      .triggered .onHit false none none { body := .seqL [
        .grant blue (.addPower (.const 1)) .thisTurn,
        .grant blue (.grantKeyword .goAgain) .thisTurn ] } ] with status := .full }

/-- The Weakest Link privately selects a card with no base defense and draws after it is discarded. -/
def MST_192_R : CardDef := { WTR.draftCard MST_192_R_meta [
    .triggered .onHitHero false none none {
      body := .prim (.inspectAndDiscardFromHand .defendingHero { missingBaseDefense := true } true) } ]
  with status := .full }

/-- A real Chi pitch used to pay the current card enables its conditional card draw. -/
def drawUsingChi (base : CardDef) (withChi withoutChi : Nat) : CardDef :=
  let draw (count : Nat) := Effect.prim (.draw .controller (.const (Int.ofNat count)))
  let condition := Condition.pitchedForCurrentPlay { subtypes := [.chi] }
  let fallback := if withoutChi == 0 then Effect.nop else draw withoutChi
  WTR.draftCard base [] (some { body := .ifThen condition (draw withChi) fallback })

/-- Unravel Aggression draws a card after a qualifying Chi pitch. -/
def MST_078_B : CardDef := { drawUsingChi MST_078_B_meta 1 0 with status := .full }

/-- Orihon of Mystic Tenets draws three cards with Chi and two otherwise. -/
def MST_080_B : CardDef := { drawUsingChi MST_080_B_meta 3 2 with status := .full }

/-- Wash Away checks for another blue card played this turn. -/
def MST_091_B : CardDef :=
  { WTR.draftCard MST_091_B_meta
      [.static_ (some (.playedOtherColorThisTurn .blue)) .self_ (.addDefense (.const 2))] with status := .full }

/-- Gravekeeping may banish one card from the graveyard of the hero attacked. -/
def gravekeeping (base : CardDef) : CardDef :=
  WTR.draftCard base [.triggered .onAttackHero false none none {
    body := .banishChosen .defendingHero .graveyard true .any .nop .nop }]

/-- Gravekeeping, red. -/
def MST_200_R : CardDef := { gravekeeping MST_200_R_meta with status := .full }

/-- Gravekeeping, yellow. -/
def MST_201_Y : CardDef := { gravekeeping MST_201_Y_meta with status := .full }

/-- Gravekeeping, blue. -/
def MST_202_B : CardDef := { gravekeeping MST_202_B_meta with status := .full }

/-- Evo Recall can put a public banished Mechanologist action on top of the deck. -/
def MST_228_B : CardDef :=
  { WTR.draftCard MST_228_B_meta [.triggered .onEquipped false none none {
    body := .prim (.putBanishedCardOnDeckTop .controller { types := [.action], supertypes := [.class_ .mechanologist] })
    }] (some { body := .prim (.equipEvo .head) }) with status := .full }

/-- Evo Heartdrive discounts the next attack action card played this turn. -/
def MST_229_B : CardDef :=
  { WTR.draftCard MST_229_B_meta [.triggered .onEquipped false none none {
    body := .grant (.nextCardCosts .attackAction 1) (.modifyCost (-1)) .thisTurn
    }] (some { body := .prim (.equipEvo .chest) }) with status := .full }

/-- Evo Shortcircuit deals one damage to a living target when equipped. -/
def MST_230_B : CardDef :=
  { WTR.draftCard MST_230_B_meta [.triggered .onEquipped false none none {
    targets := [{ kind := .livingCard false }]
    body := .prim (.dealDamageToLiving .generic (.slot 0) (.const 1))
    }] (some { body := .prim (.equipEvo .arms) }) with status := .full }

/-- Evo Speedslip grants one instance of Boost to the next attack action card played this turn. -/
def MST_231_B : CardDef :=
  { WTR.draftCard MST_231_B_meta [.triggered .onEquipped false none none {
    body := .grant (.nextCardPlayed .attackAction) (.grantKeyword .boost) .thisTurn
    }] (some { body := .prim (.equipEvo .legs) }) with status := .full }

/-- Spend X Gold and equip up to X eligible weapons or equipment from inventory. -/
def MST_226_B : CardDef :=
  { WTR.draftCard MST_226_B_meta [] (some {
      extraCosts := [{ cost := .destroyVariablePermanents .gold }]
      body := .prim (.equipmentOperation (.equipFromInventory none none)) })
    with status := .full }

/-- Supercell targets one Hyper Driver per resource and creates a token with the same steam count. -/
def MST_227_B : CardDef :=
  let driver : CardFilter := { nameIn := ["Hyper Driver"], subtypes := [.item] }
  let mechanoid : CardFilter := { nameIn := ["Construct Nitro Mechanoid"] }
  { WTR.draftCard MST_227_B_meta [] (some {
      variablePlayTargets := some (.controlled driver)
      body := .seqL [
        .prim (.instructCounters .steam (.addToDeclared driver)),
        .prim (.createTokenAmount .controller EVO.EVO_234.id .xValue (entryCounter := some .steam)),
        .ifThen (.xValueAtLeast 3) (.prim (.shufflePublicCards (.selectedFrom .banished 1 true) mechanoid)) .nop ] })
    with status := .full }

/-- Longdraw Half-glove exchanges two held cards for power on the next arrow attack. -/
def MST_232 : CardDef :=
  { WTR.draftCard MST_232_meta [
      .activated .instant false {} [{ cost := .destroySelf }, { cost := .putHeldCardsOnDeckBottom 2 }]
        none false { body := .grant (.nextAttack { subtypes := [.arrow] }) (.addPower (.const 4)) .thisTurn } ]
    with status := .full }

/-- Eloquent Eulogy creates Eloquence at combat close if a hero lost life this turn. -/
def MST_237_R : CardDef :=
  { WTR.draftCard MST_237_R_meta [.triggered .onChainClose false none (some .heroLostLifeThisTurn) {
    body := .prim (.createToken .controller DTD.DTD_233.id 1) }] with status := .full }

/-- Dust from Stillwater Shrine is the Ash associated with Miragai. -/
def MST_235_R : CardDef :=
  { UPR.ashMaterial MST_235_R_meta "Miragai" with status := .full }

/-- Two paid attack reactions give Double Trouble power and a deck banishment on a hit. -/
def doubleTrouble (base : CardDef) : CardDef :=
  let ready := some (Condition.attackReactionsAtLeast 2)
  WTR.draftCard base [
    .static_ ready .self_ (.addPower (.const 2)),
    .triggered .onHitHero false none ready { body := .prim (.banishTopDeck .defendingHero 2 false) } ]

/-- Double Trouble, red. -/
def MST_112_R : CardDef := { doubleTrouble MST_112_R_meta with status := .full }

/-- Double Trouble, yellow. -/
def MST_113_Y : CardDef := { doubleTrouble MST_113_Y_meta with status := .full }

/-- Double Trouble, blue. -/
def MST_114_B : CardDef := { doubleTrouble MST_114_B_meta with status := .full }

/-- Zen creates a Crouching Tiger and searches for a Combo card that can be played this turn. -/
def zenSearch (base : CardDef) : CardDef :=
  WTR.draftCard base [.activated .instant true { chi := 3 } [] none false {
    body := .seqL [
      DYN.createTiger 1 .hand,
      .prim (.searchDeck .controller WTR.comboFilter (some 1) .banished true (some .thisTurn)) ] } ]

/-- Zen, Tamer of Purpose. -/
def MST_046 : CardDef := { zenSearch MST_046_meta with status := .full }

/-- Zen, young. -/
def MST_047 : CardDef := { zenSearch MST_047_meta with status := .full }

/-- Stealth attacks banish action-card defenders, and the hero can borrow an opponent's blue banished cards. -/
def nuuHero (base : CardDef) : CardDef :=
  let stealth : CardFilter := { types := [.action], subtypes := [.attack], keywords := [.stealth] }
  let banish := Effect.prim (.banishAllDefendingCards (some { types := [.action] }))
  WTR.draftCard base [
    .static_ none (.allMatching .controller stealth) (.grantTrigger .onChainLinkResolves none banish),
    .activated .instant false { chi := 3 } [] none false {
      body := .prim (.banishedCardEffect (.borrowFromOpponent { color := some .blue })) } ]

/-- Nuu, Alluring Desire. -/
def MST_001 : CardDef := { nuuHero MST_001_meta with status := .full }

/-- The young Nuu shares the adult hero's two abilities. -/
def MST_002 : CardDef := { nuuHero MST_002_meta with status := .full }

/-- Spend a resource and destroy the equipment to create the indicated ephemeral card in hand. -/
def assassinReactionEquipment (base : CardDef) (token : CardId) : CardDef :=
  WTR.draftCard base [.activated .attackReaction false { resources := 1 } [{ cost := .destroySelf }]
    none false { body := .prim (.createCard .controller token (.const 1) .hand) } ]

/-- Arousing Wave creates Fang Strike at attack reaction timing. -/
def MST_006 : CardDef := { assassinReactionEquipment MST_006_meta MST_024.id with status := .full }

/-- Undertow Stilettos creates Slither at attack reaction timing. -/
def MST_007 : CardDef := { assassinReactionEquipment MST_007_meta MST_023.id with status := .full }

/-- Gorgon's Gaze banishes defending attack action cards and rewards a Chi pitched for the reaction. -/
def MST_008_Y : CardDef :=
  let banish (playable : Bool) := Effect.prim (.banishAllDefendingCards (some .attackAction) none playable)
  { WTR.draftCard MST_008_Y_meta [] (some {
      body := .seqL [
        .prim (.createCard .controller MST_023.id (.const 1) .hand),
        .ifThen (.pitchedForCurrentPlay { subtypes := [.chi] }) (banish true) (banish false) ] })
    with status := .full }

/-- Manifestation of Miragai enters with two or four counters and uses the live count for Ward. -/
def MST_031_B : CardDef :=
  let card := WTR.draftCard MST_031_B_meta [
    .static_ none .self_ (.entersWithPlayPitchCounters { subtypes := [.chi] } .plusOnePower 2),
    .static_ none .self_ (.wardByCounter .plusOnePower) ]
  { card with
    front := { card.front with
      entryCounters := [(.plusOnePower, 2)]
      keywords := card.front.keywords.filter (· != .wardVariable) }
    status := .full }

/-- Cosmic Awakening defines base power using Chi paid for this exact attack. -/
def MST_076_B : CardDef :=
  { WTR.draftCard MST_076_B_meta [
    .static_ none .self_ (.definePower (.playPitchTiers { subtypes := [.chi] } [10, 15, 20])) ] with status := .full }

/-- Visit Goldmane Estate counts qualifying Gold after creating the first token. -/
def MST_225_B : CardDef :=
  { WTR.draftCard MST_225_B_meta [] (some {
      body := .seqL [
        .prim (.createToken .controller DYN.DYN_243.id 1),
        .ifThen (.controlledGoldGe 3)
          (.prim (.createTokenAmount .controller TCC.TCC_105.id .controlledGold)) .nop ] })
    with status := .full }

/-- The public Illusionist aura condition shared by the Specters and Essences. -/
def illusionistAuraFilter : CardFilter := { supertypes := [.class_ .illusionist], subtypes := [.aura] }

/-- Rage Specter checks whether it is alone when its entry trigger resolves. -/
def MST_132_B : CardDef :=
  let card := WTR.draftCard MST_132_B_meta [
    .static_ none .self_ (.wardByTurn 6 1),
    .triggered .onEnterArena false none none {
      body := .ifThen (.controlsOtherPermanent illusionistAuraFilter) .nop
        (.prim (.gainAP .controller (.const 1))) } ]
  { card with
    front := { card.front with
      keywords := card.front.keywords.filter fun
        | .ward _ | .wardVariable => false
        | _ => true }
    status := .full }

/-- Leaving while alone establishes an unlimited shield for the next matching damage event. -/
def essenceOfAncestry (card : CardDef) (color : ColorStrip) : CardDef :=
  WTR.draftCard card [.triggered .onLeaveArena false none (some .sourceInstalledPermanent) {
    body := .ifThen (.controlsOtherPermanent illusionistAuraFilter) .nop
      (.prim (.preventAllDamageOnce .controller (some { color := some color }))) } ]

/-- Essence of Ancestry: Body. -/
def MST_137_R : CardDef := { essenceOfAncestry MST_137_R_meta .red with status := .full }

/-- Essence of Ancestry: Soul. -/
def MST_138_Y : CardDef := { essenceOfAncestry MST_138_Y_meta .yellow with status := .full }

/-- Essence of Ancestry: Mind. -/
def MST_139_B : CardDef := { essenceOfAncestry MST_139_B_meta .blue with status := .full }

/-- Put counters on the created Spectral Shield if it has no other Illusionist aura alongside it. -/
def createSolitarySpectralShield (count : Nat) : Effect :=
  .prim (.createToken .controller MON.MON_104.id 1 (reward := some {
    other := illusionistAuraFilter, kind := .plusOnePower, count }))

/-- Haunting Specter creates the token when its departure trigger resolves. -/
def hauntingSpecter (card : CardDef) : CardDef :=
  WTR.draftCard card [.triggered .onLeaveArena false none (some .sourceInstalledPermanent) {
    body := createSolitarySpectralShield 1 } ]

/-- Haunting Specter, red. -/
def MST_140_R : CardDef := { hauntingSpecter MST_140_R_meta with status := .full }

/-- Haunting Specter, yellow. -/
def MST_141_Y : CardDef := { hauntingSpecter MST_141_Y_meta with status := .full }

/-- Haunting Specter, blue. -/
def MST_142_B : CardDef := { hauntingSpecter MST_142_B_meta with status := .full }

/-- Spectral Manifestations, red. -/
def MST_152_R : CardDef :=
  { WTR.draftCard MST_152_R_meta [] (some { body := createSolitarySpectralShield 3 }) with status := .full }

/-- Spectral Manifestations, yellow. -/
def MST_153_Y : CardDef :=
  { WTR.draftCard MST_153_Y_meta [] (some { body := createSolitarySpectralShield 2 }) with status := .full }

/-- Spectral Manifestations, blue. -/
def MST_154_B : CardDef :=
  { WTR.draftCard MST_154_B_meta [] (some { body := createSolitarySpectralShield 1 }) with status := .full }

/-- Choose one Sacred Art mode, or all three in printed order after playing another blue card. -/
def sacredArt (base : CardDef) (first second : Effect) : CardDef :=
  let transcend := Effect.prim .transcendSelf
  let single (body : Effect) : ModeSpec := { otherPlayedColor := some (.blue, false), body }
  WTR.draftCard base [] (some { modes := [
    single first, single second, single transcend,
    { otherPlayedColor := some (.blue, true), body := .seqL [first, second, transcend] } ] })

/-- Sacred Art: Undercurrent Desires creates both ephemerals and can banish from one opponent's graveyard. -/
def MST_010_B : CardDef :=
  let ephemeral := Effect.seqL [
    .prim (.createCard .controller MST_024.id (.const 1) .hand),
    .prim (.createCard .controller MST_023.id (.const 1) .hand) ]
  { sacredArt MST_010_B_meta ephemeral (.prim (.banishGraveyardActionsForArcane 0)) with status := .full }

/-- Sacred Art: Immortal Lunar Shrine also counts Spectral Shields created by its first mode. -/
def MST_032_B : CardDef :=
  let create := Effect.prim (.createToken .controller MON.MON_104.id 2)
  let counters := Effect.prim (.addCounterToControlledPermanent { subtypes := [.aura], requiresWard := true }
    .plusOnePower 1 (includeStack := true) (every := true))
  { sacredArt MST_032_B_meta create counters with status := .full }

/-- Sacred Art: Jade Tiger Domain creates and strengthens Crouching Tigers. -/
def MST_053_B : CardDef :=
  let boost := Effect.grant (.allMatching .controller { nameIn := ["Crouching Tiger"] }) (.addPower (.const 1)) .thisTurn
  { sacredArt MST_053_B_meta (DYN.createTiger 2 .hand) boost with status := .full }

/-- Target a controlled aura with Ward and grant instant timing while a Spectral Shield is controlled. -/
def astralEtchings (base : CardDef) (count : Nat) : CardDef :=
  let card := WTR.draftCard base [] (some {
    targets := [{ kind := .aura .controller, filter := { requiresWard := true } }]
    requiresValidObjectTarget := true
    body := .prim (.addCounter (.slot 0) .plusOnePower (.const (Int.ofNat count))) })
  { card with front := { card.front with instantTiming := some (.controlsNamedArenaObject ["Spectral Shield"]) } }

/-- Astral Etchings, red. -/
def MST_134_R : CardDef := { astralEtchings MST_134_R_meta 3 with status := .full }

/-- Astral Etchings, yellow. -/
def MST_135_Y : CardDef := { astralEtchings MST_135_Y_meta 2 with status := .full }

/-- Astral Etchings, blue. -/
def MST_136_B : CardDef := { astralEtchings MST_136_B_meta 1 with status := .full }

/-- Tiger Taming Khakkara prepares the next Crouching Tiger for the same chain. -/
def MST_159 : CardDef :=
  { WTR.draftCard MST_159_meta [
    .activated .action true { resources := 2 } [] none true { body := .prim .weaponAttack },
    .triggered .onAttack false none none {
      body := .grant (.nextCardPlayed { CardFilter.attackAction with nameIn := ["Crouching Tiger"] }) (.addPower (.const 1)) .thisCombatChain } ]
    with status := .full }

/-- Chase the Tail rewards following a Crouching Tiger and prepares the next one. -/
def MST_161_R : CardDef :=
  { WTR.draftCard MST_161_R_meta [
    .triggered .onAttack false none (some (.prevChainLinkNamed "Crouching Tiger")) {
      body := .seqL [
        .grant .self_ (.grantKeyword .goAgain) .thisChainLink,
        .grant (.nextCardPlayed { CardFilter.attackAction with nameIn := ["Crouching Tiger"] }) (.addPower (.const 3)) .thisCombatChain ] } ]
    with status := .full }

/-- A Keikoi can be revealed and destroyed to prevent damage only while equipped face down. -/
def keikoi (base : CardDef) : CardDef :=
  WTR.draftCard base [.activated .instant false {} [{ cost := .destroySelf }] (some .sourceEquippedFaceDown)
    false { body := .prim (.preventNextDamage .controller (.const 1) .thisTurn) } ]

/-- Skycrest Keikoi. -/
def MST_071 : CardDef := { keikoi MST_071_meta with status := .full }

/-- Skybody Keikoi. -/
def MST_072 : CardDef := { keikoi MST_072_meta with status := .full }

/-- Skyhold Keikoi. -/
def MST_073 : CardDef := { keikoi MST_073_meta with status := .full }

/-- Skywalker Keikoi. -/
def MST_074 : CardDef := { keikoi MST_074_meta with status := .full }

/-- Some Cloaked equipment is destroyed at the next start phase after its ability exposes it. -/
def destroyFaceUpAtStart : Ability :=
  .triggered .onStartOfTurn false none none { body := .prim (.destroy .self_) }

/-- Aqua Seeing Shell turns face up as its activation cost is paid. -/
def MST_067 : CardDef :=
  { WTR.draftCard MST_067_meta [
    .activated .instant false { resources := 3 } [{ cost := .turnSelfFaceUp }] none false {
      body := .prim (.draw .controller (.const 1)) },
    destroyFaceUpAtStart ] with status := .full }

/-- An Aqua reaction exposes its equipment as a cost and modifies the declared attack. -/
def aquaReaction (base : CardDef) (mod : ContinuousMod) : CardDef :=
  WTR.draftCard base [
    .activated .attackReaction false { resources := 1 } [{ cost := .turnSelfFaceUp }] none false {
      targets := [{ kind := .anyAttack }]
      body := .grant (.obj (.slot 0)) mod .thisChainLink },
    destroyFaceUpAtStart ]

/-- Waves of Aqua Marine. -/
def MST_069 : CardDef := { aquaReaction MST_069_meta (.addPower (.const 1)) with status := .full }

/-- Aqua Laps. -/
def MST_070 : CardDef := { aquaReaction MST_070_meta (.grantKeyword .goAgain) with status := .full }

/-- Uphold Tradition can put a counter on a controlled Ward aura in the arena or on the stack. -/
def MST_030 : CardDef :=
  { WTR.draftCard MST_030_meta [.activated .instant false { resources := 1 } [{ cost := .turnSelfFaceUp }] none false {
    body := .prim (.addCounterToControlledPermanent { subtypes := [.aura], requiresWard := true }
      .plusOnePower 1 (includeStack := true)) } ] with status := .full }

/-- The owner can announce the hidden start trigger before its life-total condition is checked. -/
def heirloomStart : Ability :=
  .triggered .onOptionalStartOfTurnFaceDownEquipped false none none {
    body := .ifThen (.controllerLifeEq 1) (.prim (.equipmentFace .turnSourceFaceUp)) .nop }

/-- Heirloom of Snake Hide. -/
def MST_005 : CardDef := { WTR.draftCard MST_005_meta [heirloomStart] with status := .full }

/-- Heirloom of Rabbit Hide. -/
def MST_028 : CardDef := { WTR.draftCard MST_028_meta [heirloomStart] with status := .full }

/-- Heirloom of Tiger Hide. -/
def MST_049 : CardDef := { WTR.draftCard MST_049_meta [heirloomStart] with status := .full }

/-- Truths Retold exposes itself as a cost before choosing a graveyard Aura. -/
def MST_029 : CardDef :=
  { WTR.draftCard MST_029_meta [
    .activated .instant false { resources := 1 } [{ cost := .turnSelfFaceUp }] none false {
      body := .prim (.putGraveyardCardOnDeck .controller { subtypes := [.aura] } true false) } ]
    with status := .full }

/-- Koi Blessed Kimono's second trigger searches after it is turned face up. -/
def MST_068 : CardDef :=
  { WTR.draftCard MST_068_meta [
    heirloomStart,
    .triggered .onEquippedTurnedFaceUp false none none {
      body := .seqL [
        .prim (.destroy .self_),
        .prim (.searchDeck .controller { nameIn := ["Inner Chi"], subtypes := [.chi] }
          (some 1) .hand true none) ] } ]
    with status := .full }

/-- Bonds remembers public cards banished by this attack across its link's separate effects. -/
def bondsAttack (base : CardDef) (property : BanishMatchingProperty) : CardDef :=
  WTR.draftCard base [
    .triggered .onHitHero false none none {
      body := .seqL [
        .prim (.banishTopDeck .defendingHero 1 false),
        .banishChosen .defendingHero .graveyard false .any .nop .nop ] },
    .triggered (.onThisBanishesMatchingCard property) false none none {
      body := .prim (.gainLife .controller (.const 1)) } ]

/-- Bonds of Attraction, red. -/
def MST_109_R : CardDef := { bondsAttack MST_109_R_meta .color with status := .full }

/-- Bonds of Attraction, yellow. -/
def MST_110_Y : CardDef := { bondsAttack MST_110_Y_meta .color with status := .full }

/-- Bonds of Attraction, blue. -/
def MST_111_B : CardDef := { bondsAttack MST_111_B_meta .color with status := .full }

/-- Bonds of Memory, red. -/
def MST_115_R : CardDef := { bondsAttack MST_115_R_meta .name with status := .full }

/-- Bonds of Memory, yellow. -/
def MST_116_Y : CardDef := { bondsAttack MST_116_Y_meta .name with status := .full }

/-- Bonds of Memory, blue. -/
def MST_117_B : CardDef := { bondsAttack MST_117_B_meta .name with status := .full }

/-- Persuasive Prognosis looks for a card matching the color actually banished from the deck. -/
def MST_104_B : CardDef :=
  { WTR.draftCard MST_104_B_meta [
    .triggered .onHitHero false none none {
      body := .prim (.banishedCardEffect (.matchDeckTopInHand .defendingHero)) },
    .triggered (.onThisBanishesCard [{ types := [.action] }]) false none none {
      body := .prim (.gainLife .controller (.const 1)) } ] with status := .full }

/-- Twelve Petal Kāṣāya rewards each transcend and can be sacrificed to create Zen State. -/
def MST_048 : CardDef :=
  { WTR.draftCard MST_048_meta [
    .triggered .onControllerTranscends false none none {
      body := .may (.prim (.gainResource .controller (.const 1))) .nop },
    .activated .instant false { chi := 3 } [{ cost := .destroySelf }] none false {
      body := .prim (.createToken .controller CRU.CRU_075.id 1) } ] with status := .full }

/-- Traverse the Universe may find a revealed Inner Chi each time it defends. -/
def MST_066 : CardDef :=
  { WTR.draftCard MST_066_meta [.triggered .onDefend false none none {
    body := .prim (.searchDeck .controller { nameIn := ["Inner Chi"], subtypes := [.chi] }
      (some 1) .hand true none) } ] with status := .full }

/-- Mask of Wizened Whiskers puts a Combo card from the graveyard on the bottom. -/
def MST_160 : CardDef :=
  { WTR.draftCard MST_160_meta [.triggered .onDefend false none none {
    body := .prim (.putGraveyardCardOnDeck .controller WTR.comboFilter true false) } ] with status := .full }

/-- Territorial Domain gains defense while defending after a Tiger was created. -/
def MST_163_B : CardDef :=
  { WTR.draftCard MST_163_B_meta [
    .static_ (some (.and_ .sourceDefending (.createdObjectThisTurn DYN.DYN_065.id)))
      .self_ (.addDefense (.const 3)) ] with status := .full }

/-- Attune reveals the involved hero's deck top and gains both bonuses on blue. -/
def MST_075_B : CardDef :=
  let reward (hero : PlayerRef) := Effect.prim (.revealDeckTop (.grantCombatStats hero { color := some .blue } 3 3))
  { WTR.draftCard MST_075_B_meta [
      .triggered .onAttackHero false none none { body := reward .defendingHero },
      .triggered (.onDefendAttack .attackByHero) false none none { body := reward .attackingHero } ]
    with status := .full }

/-- Rowdy Locals gains power against action defenders and exchanges mandatory discards on a hit. -/
def MST_191_B : CardDef :=
  let discard := Effect.prim (.discardChoice .defendingHero .any (.const 1))
  { WTR.draftCard MST_191_B_meta [
      .static_ (some (.defendedByMatching { types := [.action] })) .self_ (.addPower (.const 2)),
      .triggered .onHitHero false none none { body := .discardChosen .controller .any .any discard .nop } ]
    with status := .full }

/-- Tooth and Claw lets the attacker reveal any number of Crouching Tigers for successive rewards. -/
def MST_051_R : CardDef :=
  let tiger : CardFilter := { nameIn := ["Crouching Tiger"] }
  { WTR.draftCard MST_051_R_meta [
      .triggered .onAttack false none none {
        body := .prim (.revealHandSubset .controller 0 false (.attackRewards tiger 1)) } ]
    with status := .full }

/-- Offer one instant-speed aura play when this Apparition leaves and no Illusionist aura remains. -/
def vengefulApparition (base : CardDef) (maximum : Nat) : CardDef :=
  let illusionistAura : CardFilter := { subtypes := [.aura], supertypes := [.class_ .illusionist] }
  let eligible : CardFilter := { subtypes := [.aura], maxCost := some maximum }
  let timing := Effect.grant (.player .controller) (.nextCardAsInstantWithEntryCounter eligible .plusOnePower) .thisTurn
  WTR.draftCard base [
    .triggered .onLeaveArena false none (some .sourceInstalledPermanent) {
      body := .ifThen (.controlledArenaObjectCountGe illusionistAura 1) .nop timing } ]

/-- Vengeful Apparition, red. -/
def MST_155_R : CardDef :=
  { vengefulApparition MST_155_R_meta 2 with status := .full }

/-- Vengeful Apparition, yellow. -/
def MST_156_Y : CardDef :=
  { vengefulApparition MST_156_Y_meta 1 with status := .full }

/-- Vengeful Apparition, blue. -/
def MST_157_B : CardDef :=
  { vengefulApparition MST_157_B_meta 0 with status := .full }

/-- Dense Blue Mist weakens attacks and suppresses hit abilities when paid for by a Chi pitch. -/
def MST_079_B : CardDef :=
  let chi : CardFilter := { subtypes := [.chi] }
  { WTR.draftCard MST_079_B_meta [] (some { body := .seqL [
      .grant (.attacksTargetingHero .controller) (.addPower (.const (-1))) .thisTurn,
      .ifThen (.pitchedForCurrentPlay chi)
        (.grant (.player .controller) .suppressAttackHitsOnHero .thisTurn) .nop ] })
    with status := .full }

/-- Stonewall Gauntlet weakens opposing attacks on the chain after defending a powered-up attack. -/
def MST_190 : CardDef :=
  { WTR.draftCard MST_190_meta [
      .triggered (.onDefendAttack .attackAboveBasePower) false none none {
        body := .grant .opposingAttacks (.addPower (.const (-1))) .thisCombatChain } ]
    with status := .full }

/-- Levels of Enlightenment offers one ordered mode for each blue pitch this turn. -/
def MST_077_B : CardDef :=
  { WTR.draftCard MST_077_B_meta [
      .triggered .onAttack false none none {
        triggerModeCount := some (.pitchedMatchingCountThisTurn { color := some .blue })
        modes := [
          { body := .prim (.draw .controller (.const 1)) },
          { body := .grant .self_ (.addPower (.const 2)) .thisChainLink },
          { body := .grant .self_ (.grantKeyword .goAgain) .thisChainLink } ] } ]
    with status := .full }

/-- Meridian Pathway spends Chi for instant-speed auras and gains Ward only from a Chi pitch. -/
def MST_027 : CardDef :=
  let card := { MST_027_meta with front := { MST_027_meta.front with keywords := [] } }
  let ward := Effect.grant .self_ (.grantKeyword (.ward 3)) .thisTurn
  { WTR.draftCard card [
      .activated .instant false { chi := 3 } [] none false {
        body := .grant (.player .controller) (.playMatchingCardsAsInstant { subtypes := [.aura] }) .thisTurn },
      .triggered (.onControlledPitch { subtypes := [.chi] }) false none none { body := .may ward .nop } ]
    with status := .full }

/-- Enigma discounts the first Spectral Shield attack activation and can create a Shield with a counter. -/
def enigma (base : CardDef) : CardDef :=
  WTR.draftCard base [
    .static_ none .self_ (.discountFirstNamedWeaponAttack "Spectral Shield" 1),
    .activated .instant true { chi := 3 } [] none false {
      body := .prim (.createToken .controller MON.MON_104.id 1 [(.plusOnePower, 1)]) } ]

/-- Enigma, Ledger of Ancestry. -/
def MST_025 : CardDef := { enigma MST_025_meta with status := .full }

/-- Enigma. -/
def MST_026 : CardDef := { enigma MST_026_meta with status := .full }

/-- Cosmo turns Ward auras into weapons and gives counter-bearing aura attacks Go Again. -/
def MST_130 : CardDef :=
  { WTR.draftCard MST_130_meta [
      .static_ none .self_ (.wardAurasAsWeapons 1),
      .static_ none .self_ .auraAttacksWithPowerCountersGoAgain ]
    with status := .full }

/-- Enigma, New Moon equips owned armor face down and can awaken its Ward. -/
def MST_238 : CardDef :=
  { WTR.draftCard MST_238_meta [
      .static_ none (.allOwnedMatchingCards .controller { types := [.equipment] }) (.grantKeyword .cloaked),
      .activated .instant false { chi := 3 } [] none false {
        targets := [{ kind := .ownEquippedFaceDown }]
        body := .prim (.equipmentFace (.turnTargetFaceUpWithWardReward (.slot 0) MON.MON_104.id 3)) } ]
    with status := .full }

/-- Shifting Winds creates Tigers from a Chi pitch and names every Tiger played later this turn. -/
def MST_052_B : CardDef :=
  { WTR.draftCard MST_052_B_meta [] (some { body := .seqL [
      .prim (.modifyCardsByName (.nameMatchingPlaysThisTurn { nameIn := ["Crouching Tiger"] })),
      .ifThen (.pitchedForCurrentPlay { subtypes := [.chi] }) (DYN.createTiger 2 .hand) .nop ] })
    with status := .full }

/-- Siren's Call chooses a blue card from the defending hero's hand and draws after it defends. -/
def MST_009_R : CardDef :=
  { WTR.draftCard MST_009_R_meta [] (some {
      body := .prim (.privateCardMove (.inspectForDefender (.hand { color := some .blue }))) })
    with status := .full }

/-- Intimate Inducement strengthens a declared attack and recruits one defender from the deck. -/
def intimateInducement (card : CardDef) (count : Nat) : CardDef :=
  let attack := { CardFilter.attackAction with anySupertypes := [.class_ .assassin, .talent .mystic] }
  WTR.draftCard card [] (some {
    targets := [{ kind := .attackOnChainOrQueue, filter := attack }]
    body := .seqL [
      .grant (.obj (.slot 0)) (.addPower (.const 1)) .thisChainLink,
      .prim (.privateCardMove (.inspectForDefender (.deckTop count .blue))) ] })

/-- Intimate Inducement, red. -/
def MST_017_R : CardDef := { intimateInducement MST_017_R_meta 4 with status := .full }
/-- Intimate Inducement, yellow. -/
def MST_018_Y : CardDef := { intimateInducement MST_018_Y_meta 3 with status := .full }
/-- Intimate Inducement, blue. -/
def MST_019_B : CardDef := { intimateInducement MST_019_B_meta 2 with status := .full }

/-- An alternative payment for the aura removes three power counters from controlled auras. -/
def MST_131_R : CardDef :=
  { WTR.draftCard MST_131_R_meta [] (some {
      extraCosts := [{ cost := .countersInsteadOfResources { subtypes := [.aura] } .plusOnePower 3, optional := true }]
    }) with status := .full }

/-- Restless Coalescence gathers power counters and can trade one for a Spectral Shield. -/
def MST_133_Y : CardDef :=
  { WTR.draftCard MST_133_Y_meta [
      .triggered .onEnterArena false none none {
        body := .prim (.instructCounters .plusOnePower (.gather { subtypes := [.aura] })) },
      .activated .instant true {} [{ cost := .removeCounters .plusOnePower 1 }] none false {
        body := .prim (.createToken .controller MON.MON_104.id 1) } ]
    with status := .full }

/-- Choose the low-base-power pump, the separate hit trigger, or both with independent targets. -/
def lowPowerOrHitReaction (card : CardDef) (power : Int) (hitFilter : CardFilter)
    (trigger : Trigger) (reward : Effect) : CardDef :=
  let low : TargetSpec := { kind := .attackOnChainOrQueue, filter := { CardFilter.attackAction with maxBasePower := some 1 } }
  let eligible : TargetSpec := { kind := .attackOnChainOrQueue, filter := hitFilter }
  let pump := Effect.grant (.obj (.slot 0)) (.addPower (.const power)) .thisChainLink
  let onHit (slot : Nat) := Effect.grant (.obj (.slot slot)) (.grantTrigger trigger none reward) .thisChainLink
  WTR.draftCard card [] (some { modes := [
    { targets := [low], body := pump },
    { targets := [eligible], body := onHit 0 },
    { targets := [low, eligible], body := .seqL [pump, onHit 1] } ] })

/-- Just a Nick can strengthen a small attack or give a Stealth attack a banishment trigger. -/
def MST_105_R : CardDef :=
  { lowPowerOrHitReaction MST_105_R_meta 5 { keywords := [.stealth] }
      .onHitHero (.prim (.banishTopDeck .defendingHero 1 false))
    with status := .full }

/-- Maul can strengthen a small attack or give a Tiger the ability to create two more upon hitting. -/
def MST_162_Y : CardDef :=
  { lowPowerOrHitReaction MST_162_Y_meta 3 { nameIn := ["Crouching Tiger"] }
      .onHit (DYN.createTiger 2 (.banished .thisTurn))
    with status := .full }

/-- Mask of Recurring Nightmares makes the actual defending hero choose a hand card to banish. -/
def MST_004 : CardDef :=
  { WTR.draftCard MST_004_meta [
      .activated .attackReaction true { chi := 3 } [] none false {
        targets := [{ kind := .defendingHero true }]
        body := .banishChosen (.ownerOfSlot 0) .hand false .any .nop .nop } ]
    with status := .full }

/-- Bonds of Agony rewards three attack reactions with power and a hit-based name search. -/
def MST_103_B : CardDef :=
  let qualified := Condition.attackReactionsAtLeast 3
  { WTR.draftCard MST_103_B_meta [
      .static_ (some qualified) .self_ (.addPower (.const 3)),
      .triggered .onHitHero false none (some qualified) {
        body := .prim (.privateCardMove (.chooseBanishNameFromHand .defendingHero 3)) } ]
    with status := .full }

/-- Behavior overrides for the generated MST metadata. -/
def overrides : List CardDef := [
  MST_000,
  MST_004, MST_009_R, MST_017_R, MST_018_Y, MST_019_B, MST_025, MST_026, MST_027, MST_051_R, MST_052_B, MST_103_B, MST_105_R, MST_130, MST_131_R, MST_133_Y, MST_162_Y, MST_238, MST_077_B, MST_079_B, MST_190, MST_155_R, MST_156_Y, MST_157_B,
  MST_048, MST_066, MST_075_B, MST_160, MST_163_B, MST_191_B,
  MST_104_B, MST_109_R, MST_110_Y, MST_111_B, MST_115_R, MST_116_Y, MST_117_B,
  MST_005, MST_028, MST_029, MST_049, MST_068,
  MST_030, MST_067, MST_069, MST_070, MST_071, MST_072, MST_073, MST_074,
  MST_001, MST_002, MST_006, MST_007, MST_008_Y, MST_031_B, MST_076_B, MST_225_B,
  MST_132_B, MST_137_R, MST_138_Y, MST_139_B, MST_140_R, MST_141_Y, MST_142_B, MST_152_R, MST_153_Y, MST_154_B,
  MST_010_B, MST_032_B, MST_053_B, MST_134_R, MST_135_Y, MST_136_B, MST_159, MST_161_R,
  MST_046, MST_047,
  MST_112_R, MST_113_Y, MST_114_B,
  MST_235_R,
  MST_226_B, MST_227_B, MST_228_B, MST_229_B, MST_230_B, MST_231_B, MST_232, MST_237_R,
  MST_200_R, MST_201_Y, MST_202_B,
  MST_091_B,

  MST_078_B, MST_080_B,
  MST_192_R,
  MST_003,
  MST_206_R, MST_207_Y, MST_208_B,
  MST_014_R, MST_015_Y, MST_016_B, MST_020_R, MST_021_Y, MST_022_B, MST_037_R, MST_038_Y, MST_039_B, MST_040_R, MST_041_Y, MST_042_B,
  MST_081_B,
  MST_023, MST_024,
  MST_011_R, MST_012_Y, MST_013_B, MST_034_R, MST_035_Y, MST_036_B,
  MST_054_R, MST_055_Y, MST_056_B,
  MST_106_R, MST_107_Y, MST_108_B, MST_118_R, MST_119_Y, MST_120_B,
  MST_121_R, MST_122_Y, MST_123_B, MST_124_R, MST_125_Y, MST_126_B,
  MST_193_Y, MST_194_R, MST_195_Y, MST_196_B,
  MST_164_R, MST_165_Y, MST_166_B,
  MST_173_R, MST_174_Y, MST_175_B, MST_176_R, MST_177_Y, MST_178_B,
  MST_050, MST_057_R, MST_058_Y, MST_059_B,
  MST_060_R, MST_061_Y, MST_062_B, MST_063_R, MST_064_Y, MST_065_B,
  MST_233_R, MST_234_R, MST_236_R,
  MST_127_R, MST_128_Y, MST_129_B,
  MST_197_R, MST_198_R, MST_199_R, MST_203_R, MST_204_Y, MST_205_B,
  MST_143_R, MST_144_Y, MST_145_B, MST_146_R, MST_147_Y, MST_148_B,
  MST_033_R, MST_043_R, MST_044_Y, MST_045_B, MST_084_B, MST_085_B, MST_086_B,
  MST_149_R, MST_150_Y, MST_151_B, MST_082_B, MST_083_B, MST_087_B, MST_088_B, MST_089_B, MST_090_B,
  MST_092_B, MST_093_B, MST_094_B, MST_095_B, MST_096_B, MST_097_B, MST_098_B, MST_099_B, MST_100_B, MST_101_B, MST_102_B,
  MST_185_R, MST_186_Y, MST_187_B, MST_212_R, MST_213_Y, MST_214_B, MST_218_R, MST_219_Y, MST_220_B]

/-- Logical cards first printed in Part the Mistveil and its launch decks. -/
def mstCards : List CardDef :=
  Meta.allMeta.map fun base => (overrides.find? (fun card => card.id == base.id)).getD base

end FabCards.MST

end

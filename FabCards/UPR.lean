module

public import FabCards.UPR.Meta
public import FabCards.WTR
public import FabCards.ELE
public import FabCards.EVR

@[expose] public section

namespace FabCards.UPR

open Fab FabCards.UPR.Meta

/-- Aether Ashwing uses the standard Arcane Barrier offered to its controller. -/
def UPR_042 : CardDef := { UPR_042_meta with status := .full }

/-- Red Dust Runner Outlaw. -/
def UPR_066_R : CardDef := { UPR_066_R_meta with status := .full }

/-- Yellow Dust Runner Outlaw. -/
def UPR_067_Y : CardDef := { UPR_067_Y_meta with status := .full }

/-- Blue Dust Runner Outlaw. -/
def UPR_068_B : CardDef := { UPR_068_B_meta with status := .full }

/-- Red Rebellious Rush. -/
def UPR_072_R : CardDef := { UPR_072_R_meta with status := .full }

/-- Yellow Rebellious Rush. -/
def UPR_073_Y : CardDef := { UPR_073_Y_meta with status := .full }

/-- Blue Rebellious Rush. -/
def UPR_074_B : CardDef := { UPR_074_B_meta with status := .full }

/-- Red Ronin Renegade. -/
def UPR_078_R : CardDef := { UPR_078_R_meta with status := .full }

/-- Yellow Ronin Renegade. -/
def UPR_079_Y : CardDef := { UPR_079_Y_meta with status := .full }

/-- Blue Ronin Renegade. -/
def UPR_080_B : CardDef := { UPR_080_B_meta with status := .full }

/-- Red Critical Strike. -/
def UPR_206_R : CardDef := { UPR_206_R_meta with status := .full }

/-- Yellow Critical Strike. -/
def UPR_207_Y : CardDef := { UPR_207_Y_meta with status := .full }

/-- Blue Critical Strike. -/
def UPR_208_B : CardDef := { UPR_208_B_meta with status := .full }

/-- Give a printed spell its base arcane damage and living-card target. -/
def arcaneToLiving (base : CardDef) (amount : Nat) : CardDef :=
  let effect : EffectDef :=
    { targets := [{ kind := .livingCard }]
      body := .prim (.dealDamageToLiving .arcane (.slot 0) (.const amount)) }
  { base with front := { base.front with playEffect := some effect } }

/-- Resolve the follow-up only if a fused spell actually damaged its declared hero. -/
def iceFusionWithHeroDamageReward (base : CardDef) (amount : Nat) (reward : Effect) : CardDef :=
  ELE.singleTalentFusion base .ice [] (.seqL [
    .prim (.dealDamageToLiving .arcane (.slot 0) (.const amount)),
    .ifThen (.heroInGame (.ownerOfSlot 0))
      (.ifThen (.and_ (.fusedWith .ice) .sourceDealtArcaneDamage) reward .nop) .nop ])
    [{ kind := .livingCard }]

/-- Aether Icevein lets the damaged hero pay two resources to keep their card. -/
def aetherIcevein (base : CardDef) (amount : Nat) : CardDef :=
  let hero := PlayerRef.ownerOfSlot 0
  iceFusionWithHeroDamageReward base amount
    (.unlessPayResources hero 2 (.prim (.discardChoice hero .any (.const 1))))

/-- Aether Icevein, red. -/
def UPR_113_R : CardDef := { aetherIcevein UPR_113_R_meta 5 with status := .full }

/-- Aether Icevein, yellow. -/
def UPR_114_Y : CardDef := { aetherIcevein UPR_114_Y_meta 4 with status := .full }

/-- Aether Icevein, blue. -/
def UPR_115_B : CardDef := { aetherIcevein UPR_115_B_meta 3 with status := .full }

/-- Polar Cap creates a Frostbite for the hero it damaged when fused. -/
def polarCap (base : CardDef) (amount : Nat) : CardDef :=
  iceFusionWithHeroDamageReward base amount (.prim (.createToken (.ownerOfSlot 0) ELE.ELE_111.id 1))

/-- Polar Cap, red. -/
def UPR_122_R : CardDef := { polarCap UPR_122_R_meta 4 with status := .full }

/-- Polar Cap, yellow. -/
def UPR_123_Y : CardDef := { polarCap UPR_123_Y_meta 3 with status := .full }

/-- Polar Cap, blue. -/
def UPR_124_B : CardDef := { polarCap UPR_124_B_meta 2 with status := .full }

/-- Encase freezes a hero and their equipment when it was fused and deals damage to that hero. -/
def UPR_104_R : CardDef :=
  { iceFusionWithHeroDamageReward UPR_104_R_meta 3
      (.prim (.freezeHeroAndEquipment (.ownerOfSlot 0))) with status := .full }

/-- Thaw declares its mode and exact target from the graveyard before the layer is stacked. -/
def UPR_086_R : CardDef :=
  let optionalBanish (reward : Effect) := Effect.may
    (.ifThen .sourceInGraveyard (.seqL [.prim (.banish .self_ false), reward]) .nop) .nop
  let trigger : EffectDef := {
    modes := [
      { label := some "Destroy a Frostbite", targets := [
          { kind := .anyPermanent, filter := { nameIn := ["Frostbite"] } }]
        body := optionalBanish (.prim (.destroy (.slot 0))) },
      { label := some "Destroy an Ice affliction", targets := [
          { kind := .anyPermanent, filter := { supertypes := [.talent .ice], subtypes := [.affliction] } }]
        body := optionalBanish (.prim (.destroy (.slot 0))) },
      { label := some "Unfreeze a frozen card", targets := [{ kind := .frozenCard }]
        body := optionalBanish (.prim (.freezeObject (.slot 0) false true)) } ] }
  { WTR.draftCard UPR_086_R_meta [
    .triggered .onStartOfTurnInGraveyard false none none trigger ] with status := .full }

/-- Channel the Bleak Expanse suppresses effect-based draw, reveal, and deck searching for every hero. -/
def UPR_138_B : CardDef :=
  { WTR.draftCard UPR_138_B_meta [
    .static_ none .self_ .forbidEffectDrawRevealSearch,
    ELE.channelMaintenance (.talent .ice) ] with status := .full }

/-- Freezing Point counts the target's Frostbites, Ice afflictions, and frozen cards on resolution. -/
def UPR_105_R : CardDef :=
  let hero := PlayerRef.ownerOfSlot 0
  let frostbite : CardFilter := { nameIn := ["Frostbite"], types := [.token] }
  let iceAffliction : CardFilter := { supertypes := [.talent .ice], subtypes := [.affliction] }
  let ordinary := Effect.prim (.dealDamage .arcane hero (.const 5))
  let fused := Effect.prim (.dealDamage .arcane hero
    (.controlledCardCountPlus hero [frostbite, iceAffliction] true 5))
  { ELE.singleTalentFusion UPR_105_R_meta .ice [] (.ifThen (.fusedWith .ice) fused ordinary)
      [{ kind := .hero }] with status := .full }

/-- A fused Sigil creates one Frostbite for each point of the next arcane damage dealt to a hero. -/
def sigilOfPermafrost (base : CardDef) : CardDef :=
  ELE.singleTalentFusion base .ice []
    (.ifThen (.fusedWith .ice) (.onNextHeroArcaneDamageCreate ELE.ELE_111.id) .nop)

/-- Sigil of Permafrost, red. -/
def UPR_106_R : CardDef := { sigilOfPermafrost UPR_106_R_meta with status := .full }
/-- Sigil of Permafrost, yellow. -/
def UPR_107_Y : CardDef := { sigilOfPermafrost UPR_107_Y_meta with status := .full }
/-- Sigil of Permafrost, blue. -/
def UPR_108_B : CardDef := { sigilOfPermafrost UPR_108_B_meta with status := .full }

/-- Ice Eternal creates X Frostbites and, when fused, counts all those now controlled by its target. -/
def UPR_109_B : CardDef :=
  let hero := PlayerRef.ownerOfSlot 0
  let frostbite : CardFilter := { nameIn := ["Frostbite"], types := [.token] }
  { ELE.singleTalentFusion UPR_109_B_meta .ice [] (.seqL [
      .prim (.createTokenAmount hero ELE.ELE_111.id .xValue),
      .ifThen (.fusedWith .ice)
        (.prim (.dealDamage .arcane hero (.controlledCardCountPlus hero [frostbite] false 0))) .nop ])
      [{ kind := .hero }] with status := .full }

/-- Fused Succumb to Winter can destroy its target even when the arcane damage was fully prevented. -/
def succumbToWinter (base : CardDef) (amount : Nat) : CardDef :=
  ELE.singleTalentFusion base .ice [] (.seqL [
    .prim (.dealDamageToLiving .arcane (.slot 0) (.const amount)),
    .ifThen (.fusedWith .ice)
      (.ifThen (.heroInGame (.ownerOfSlot 0))
        (.prim (.destroyFrozenArsenal (.ownerOfSlot 0))) (.prim (.destroyFrozenAlly (.slot 0)))) .nop ])
    [{ kind := .livingCard }]

/-- Succumb to Winter, red. -/
def UPR_110_R : CardDef := { succumbToWinter UPR_110_R_meta 5 with status := .full }

/-- Succumb to Winter, yellow. -/
def UPR_111_Y : CardDef := { succumbToWinter UPR_111_Y_meta 4 with status := .full }

/-- Succumb to Winter, blue. -/
def UPR_112_B : CardDef := { succumbToWinter UPR_112_B_meta 3 with status := .full }

/-- Brain Freeze reveals the chosen opponent's hand and makes a mandatory choice when fused. -/
def brainFreeze (base : CardDef) (maxCost : Nat) : CardDef :=
  let opponent := PlayerRef.ownerOfSlot 0
  let eligible : CardFilter := { types := [.action], maxCost := some maxCost }
  ELE.singleTalentFusion base .ice []
    (.ifThen (.fusedWith .ice)
      (.prim (.revealHandThenMove opponent eligible .topOfDeck))
      (.prim (.revealHand opponent)))
    [{ kind := .opposingHero }]

/-- Brain Freeze, red. -/
def UPR_116_R : CardDef := { brainFreeze UPR_116_R_meta 2 with status := .full }

/-- Brain Freeze, yellow. -/
def UPR_117_Y : CardDef := { brainFreeze UPR_117_Y_meta 1 with status := .full }

/-- Brain Freeze, blue. -/
def UPR_118_B : CardDef := { brainFreeze UPR_118_B_meta 0 with status := .full }

/-- Insidious Chill spends a frost counter for each Ice Fusion and destroys itself when emptied. -/
def UPR_140_B : CardDef :=
  let hero := PlayerRef.ownerOfSlot 0
  let frost := CounterKind.named "frost"
  let active := Condition.and_ (.sourceInArena none) (.not_ (.sourceCounterLt frost 1))
  let payment := Effect.unlessPayResources hero 2 (.prim (.discardChoice hero .any (.const 1)))
  let base := WTR.draftCard UPR_140_B_meta [
    .triggered (.onCountersEmptied frost) false none none { body := .prim (.destroy .self_) },
    .triggered (.onTalentFusion .ice) false none none {
      targets := [{ kind := .hero }]
      body := .ifThen active (.seqL [.prim (.removeCounter .self_ frost (.const 1)), payment]) .nop } ]
  { base with front := { base.front with entryCounters := [(frost, 3)] }, status := .full }

/-- On the next Ice Fusion this turn, the caster chooses which hero receives Frostbites. -/
def isenhowlWeathervane (base : CardDef) (count : Nat) : CardDef :=
  WTR.draftCard base [] (some {
    body := .onNextTalentFusionThisTurn .ice (.prim (.createToken (.ownerOfSlot 0) ELE.ELE_111.id count)) })

/-- Isenhowl Weathervane, red. -/
def UPR_141_R : CardDef := { isenhowlWeathervane UPR_141_R_meta 4 with status := .full }

/-- Isenhowl Weathervane, yellow. -/
def UPR_142_Y : CardDef := { isenhowlWeathervane UPR_142_Y_meta 3 with status := .full }

/-- Isenhowl Weathervane, blue. -/
def UPR_143_B : CardDef := { isenhowlWeathervane UPR_143_B_meta 2 with status := .full }

/-- Fused Icebind freezes an arsenal card after damaging its hero. -/
def icebind (base : CardDef) (amount : Nat) : CardDef :=
  iceFusionWithHeroDamageReward base amount (.prim (.freezeChosenCard (.ownerOfSlot 0) .arsenal))

/-- Icebind, red. -/
def UPR_119_R : CardDef := { icebind UPR_119_R_meta 3 with status := .full }

/-- Icebind, yellow. -/
def UPR_120_Y : CardDef := { icebind UPR_120_Y_meta 2 with status := .full }

/-- Icebind, blue. -/
def UPR_121_B : CardDef := { icebind UPR_121_B_meta 1 with status := .full }

/-- Cold Snap offers a payment before freezing an arsenal card or Ally, and rewards arsenal plays. -/
def coldSnap (base : CardDef) (cost : Nat) : CardDef :=
  let hero := PlayerRef.ownerOfSlot 0
  WTR.draftCard base [] (some {
    targets := [{ kind := .hero }]
    body := .seqL [
      .unlessPayResources hero cost (.prim (.freezeChosenCard hero .arsenalOrAlly)),
      .ifThen .playedFromArsenal (.prim (.draw .controller (.const 1))) .nop ] })

/-- Cold Snap, red. -/
def UPR_147_R : CardDef := { coldSnap UPR_147_R_meta 3 with status := .full }

/-- Cold Snap, yellow. -/
def UPR_148_Y : CardDef := { coldSnap UPR_148_Y_meta 2 with status := .full }

/-- Cold Snap, blue. -/
def UPR_149_B : CardDef := { coldSnap UPR_149_B_meta 1 with status := .full }

/-- Glacial Horns freezes up to one arsenal card and up to one Ally of the same chosen hero. -/
def UPR_137 : CardDef :=
  { WTR.draftCard UPR_137_meta [.activated .action false { actionPoints := 1 } [{ cost := .destroySelf }]
      none true { body := .prim .chooseHeroToFreeze }] with status := .full }

/-- Dampen shields only against arcane damage, in the amount its own damage dealt. -/
def dampen (base : CardDef) (amount : Nat) : CardDef :=
  let previous : VarId := ⟨0⟩
  WTR.draftCard base [] (some {
    targets := [{ kind := .livingCard }]
    body := .bindNumber previous .sourceArcaneDamage (.seqL [
      .prim (.dealDamageToLiving .arcane (.slot 0) (.const amount)),
      .prim (.preventNextDamage .controller (.sourceArcaneDamageSince previous) .thisTurn (some .arcane)) ]) })

/-- Dampen, red. -/
def UPR_170_R : CardDef := { dampen UPR_170_R_meta 4 with status := .full }

/-- Dampen, yellow. -/
def UPR_171_Y : CardDef := { dampen UPR_171_Y_meta 3 with status := .full }

/-- Dampen, blue. -/
def UPR_172_B : CardDef := { dampen UPR_172_B_meta 2 with status := .full }

/-- Aether Hail, red. -/
def UPR_127_R : CardDef := { arcaneToLiving UPR_127_R_meta 4 with status := .full }

/-- Aether Hail, yellow. -/
def UPR_128_Y : CardDef := { arcaneToLiving UPR_128_Y_meta 3 with status := .full }

/-- Aether Hail, blue. -/
def UPR_129_B : CardDef := { arcaneToLiving UPR_129_B_meta 2 with status := .full }

/-- Frosting, red. -/
def UPR_130_R : CardDef := { arcaneToLiving UPR_130_R_meta 3 with status := .full }

/-- Frosting, yellow. -/
def UPR_131_Y : CardDef := { arcaneToLiving UPR_131_Y_meta 2 with status := .full }

/-- Frosting, blue. -/
def UPR_132_B : CardDef := { arcaneToLiving UPR_132_B_meta 1 with status := .full }

/-- Ice Bolt, red. -/
def UPR_133_R : CardDef := { arcaneToLiving UPR_133_R_meta 5 with status := .full }

/-- Ice Bolt, yellow. -/
def UPR_134_Y : CardDef := { arcaneToLiving UPR_134_Y_meta 4 with status := .full }

/-- Ice Bolt, blue. -/
def UPR_135_B : CardDef := { arcaneToLiving UPR_135_B_meta 3 with status := .full }

/-- Aether Dart, red. -/
def UPR_173_R : CardDef := { arcaneToLiving UPR_173_R_meta 3 with status := .full }

/-- Aether Dart, yellow. -/
def UPR_174_Y : CardDef := { arcaneToLiving UPR_174_Y_meta 2 with status := .full }

/-- Aether Dart, blue. -/
def UPR_175_B : CardDef := { arcaneToLiving UPR_175_B_meta 1 with status := .full }

/-- Quelling Robe uses the standard paid Quell prevention. -/
def UPR_184 : CardDef := { UPR_184_meta with status := .full }

/-- Quelling Sleeves use the standard paid Quell prevention. -/
def UPR_185 : CardDef := { UPR_185_meta with status := .full }

/-- Quelling Slippers use the standard paid Quell prevention. -/
def UPR_186 : CardDef := { UPR_186_meta with status := .full }

/-- Remove a base property from cards the hit hero owns until the end of their next turn. -/
def ownedPropertyHitAttack (base : CardDef) (property : OwnedBaseProperty) : CardDef :=
  WTR.draftCard base [.triggered .onHitHero false none none {
    body := .grant (.player .defendingHero) (.loseOwnedBaseProperty property) .untilEndOfNextTurn }]

/-- Erase Face removes the hit hero's cards' base class and talent types. -/
def UPR_187_R : CardDef := { ownedPropertyHitAttack UPR_187_R_meta .classAndTalent with status := .full }

/-- Set the life gain for a printed Healing Balm. -/
def healingBalm (base : CardDef) (amount : Nat) : CardDef :=
  let effect : EffectDef := { body := .prim (.gainLife .controller (.const amount)) }
  { base with front := { base.front with playEffect := some effect } }

/-- Healing Balm, red. -/
def UPR_215_R : CardDef := { healingBalm UPR_215_R_meta 3 with status := .full }

/-- Healing Balm, yellow. -/
def UPR_216_Y : CardDef := { healingBalm UPR_216_Y_meta 2 with status := .full }

/-- Healing Balm, blue. -/
def UPR_217_B : CardDef := { healingBalm UPR_217_B_meta 1 with status := .full }

/-- Create the printed number of Frostbite tokens for the declared hero. -/
def arcticIncarceration (base : CardDef) (amount : Nat) : CardDef :=
  { base with front := { base.front with playEffect := some {
      targets := [{ kind := .hero }]
      body := .prim (.createToken (.ownerOfSlot 0) FabCards.ELE.Meta.ELE_111_meta.id amount) } } }

/-- Arctic Incarceration, red. -/
def UPR_144_R : CardDef := { arcticIncarceration UPR_144_R_meta 3 with status := .full }

/-- Arctic Incarceration, yellow. -/
def UPR_145_Y : CardDef := { arcticIncarceration UPR_145_Y_meta 2 with status := .full }

/-- Arctic Incarceration, blue. -/
def UPR_146_B : CardDef := { arcticIncarceration UPR_146_B_meta 1 with status := .full }

/-- Destroy the aura, resolve each Opt in sequence, then draw a card. -/
def readTheRipples (base : CardDef) (count : Nat) : CardDef :=
  let sequence := [Effect.prim (.destroy .self_)] ++
    List.replicate count (.prim (.opt .controller 1)) ++ [.prim (.draw .controller (.const 1))]
  WTR.draftCard base [.triggered .onStartOfEndPhase false none none { body := .seqL sequence }]

/-- Offer to exchange one card from hand and keep the printed arsenal Go Again. -/
def tradeIn (base : CardDef) : CardDef :=
  let exchange := Effect.may
    (.discardChosen .controller .any .any (.prim (.draw .controller (.const 1))) .nop) .nop
  WTR.draftCard base [
    .triggered .onAttack false none none {
      body := .ifThen (.zoneEmpty .controller .hand) .nop exchange },
    .static_ (some .playedFromArsenal) .self_ (.grantKeyword .goAgain)]

/-- Read the Ripples, red. -/
def UPR_176_R : CardDef := { readTheRipples UPR_176_R_meta 3 with status := .full }

/-- Read the Ripples, yellow. -/
def UPR_177_Y : CardDef := { readTheRipples UPR_177_Y_meta 2 with status := .full }

/-- Read the Ripples, blue. -/
def UPR_178_B : CardDef := { readTheRipples UPR_178_B_meta 1 with status := .full }

/-- Singe deals arcane damage to one hero and a bounded selection of their Allies. -/
def singe (base : CardDef) (maximum : Nat) : CardDef :=
  WTR.draftCard base [] (some {
    targets := [{ kind := .hero },
      { kind := .livingCard false, filter := { subtypes := [.ally] }, minCount := 0, maxCount := some maximum }]
    body := .prim (.arcaneDamageToMany (.declaredHeroAndAllies 1)) })

/-- Singe, red. -/
def UPR_179_R : CardDef := { singe UPR_179_R_meta 3 with status := .full }

/-- Singe, yellow. -/
def UPR_180_Y : CardDef := { singe UPR_180_Y_meta 2 with status := .full }

/-- Singe, blue. -/
def UPR_181_B : CardDef := { singe UPR_181_B_meta 1 with status := .full }


/-- Trade In, red. -/
def UPR_212_R : CardDef := { tradeIn UPR_212_R_meta with status := .full }

/-- Trade In, yellow. -/
def UPR_213_Y : CardDef := { tradeIn UPR_213_Y_meta with status := .full }

/-- Trade In, blue. -/
def UPR_214_B : CardDef := { tradeIn UPR_214_B_meta with status := .full }


/-- Crown of Providence exchanges one card when it defends. -/
def UPR_182 : CardDef := { WTR.draftCard UPR_182_meta [
    .triggered .onDefend false none none { body := .prim (.privateCardMove .cycleHandOrArsenal) }]
  with status := .full }

/-- A bonus for controlling multiple links of the same supertype on the open chain. -/
def draconicLinkBonus (modifier : ContinuousMod) : Ability :=
  .static_ (some (.controlledChainLinksGe (.talent .draconic) 2)) .self_ modifier

/-- Searing Emberblade's attack inherits its Go Again once the threshold is met. -/
def UPR_046 : CardDef :=
  { WTR.draftCard UPR_046_meta [WTR.weaponAttackAbility 2, draconicLinkBonus (.grantKeyword .goAgain)]
    with status := .full }

/-- Cinderskin Devotion, red. -/
def UPR_063_R : CardDef :=
  { WTR.draftCard UPR_063_R_meta [draconicLinkBonus (.grantKeyword .goAgain)] with status := .full }

/-- Cinderskin Devotion, yellow. -/
def UPR_064_Y : CardDef :=
  { WTR.draftCard UPR_064_Y_meta [draconicLinkBonus (.grantKeyword .goAgain)] with status := .full }

/-- Cinderskin Devotion, blue. -/
def UPR_065_B : CardDef :=
  { WTR.draftCard UPR_065_B_meta [draconicLinkBonus (.grantKeyword .goAgain)] with status := .full }

/-- Lava Vein Loyalty, red. -/
def UPR_069_R : CardDef :=
  { WTR.draftCard UPR_069_R_meta [draconicLinkBonus (.grantKeyword .goAgain)] with status := .full }

/-- Lava Vein Loyalty, yellow. -/
def UPR_070_Y : CardDef :=
  { WTR.draftCard UPR_070_Y_meta [draconicLinkBonus (.grantKeyword .goAgain)] with status := .full }

/-- Lava Vein Loyalty, blue. -/
def UPR_071_B : CardDef :=
  { WTR.draftCard UPR_071_B_meta [draconicLinkBonus (.grantKeyword .goAgain)] with status := .full }

/-- Draw two cards after controlling four Draconic chain links. -/
def UPR_089_R : CardDef :=
  let card := WTR.draftCard UPR_089_R_meta [] (some { body := .prim (.draw .controller (.const 2)) })
  { card with front := { card.front with playRequirement := some (.needsChainLinks (.talent .draconic) 4) }
              status := .full }

/-- Phoenix Flame gains power on the second Draconic chain link or later. -/
def UPR_101_R : CardDef :=
  { WTR.draftCard UPR_101_R_meta [draconicLinkBonus (.addPower (.const 1))] with status := .full }

/-- Gain one life when attacking or defending while below an opponent's life total. -/
def fightingSpirit (base : CardDef) : CardDef :=
  let recover (event : Trigger) := Ability.triggered event false none (some .lessLifeThanOpponent) {
    body := .prim (.gainLife .controller (.const 1)) }
  WTR.draftCard base [recover .onAttack, recover .onDefend]

/-- Fyendal's Fighting Spirit, red. -/
def UPR_194_R : CardDef := { fightingSpirit UPR_194_R_meta with status := .full }

/-- Fyendal's Fighting Spirit, yellow. -/
def UPR_195_Y : CardDef := { fightingSpirit UPR_195_Y_meta with status := .full }

/-- Fyendal's Fighting Spirit, blue. -/
def UPR_196_B : CardDef := { fightingSpirit UPR_196_B_meta with status := .full }

/-- Ward applies until the Aura is destroyed by prevention or its own phase trigger. -/
def sigilOfProtection (base : CardDef) : CardDef :=
  WTR.draftCard base [.triggered .onStartOfActionPhase false none none {
    body := .prim (.destroy .self_) }]

/-- Sigil of Protection, red. -/
def UPR_218_R : CardDef := { sigilOfProtection UPR_218_R_meta with status := .full }

/-- Sigil of Protection, yellow. -/
def UPR_219_Y : CardDef := { sigilOfProtection UPR_219_Y_meta with status := .full }

/-- Sigil of Protection, blue. -/
def UPR_220_B : CardDef := { sigilOfProtection UPR_220_B_meta with status := .full }

/-- Create an Ash token when this attack's specified event occurs. -/
def ashOnAttackEvent (trigger : Trigger) (base : CardDef) : CardDef :=
  WTR.draftCard base [
    .triggered trigger false none none { body := .prim (.createToken .controller UPR_043_meta.id 1) }]

/-- Dunebreaker Cenipai, red. -/
def UPR_021_R : CardDef :=
  { ashOnAttackEvent .onDestroy UPR_021_R_meta with status := .full }

/-- Dunebreaker Cenipai, yellow. -/
def UPR_022_Y : CardDef :=
  { ashOnAttackEvent .onDestroy UPR_022_Y_meta with status := .full }

/-- Dunebreaker Cenipai, blue. -/
def UPR_023_B : CardDef :=
  { ashOnAttackEvent .onDestroy UPR_023_B_meta with status := .full }

/-- Embermaw Cenipai, red. -/
def UPR_027_R : CardDef :=
  { ashOnAttackEvent .onDestroy UPR_027_R_meta with status := .full }

/-- Embermaw Cenipai, yellow. -/
def UPR_028_Y : CardDef :=
  { ashOnAttackEvent .onDestroy UPR_028_Y_meta with status := .full }

/-- Embermaw Cenipai, blue. -/
def UPR_029_B : CardDef :=
  { ashOnAttackEvent .onDestroy UPR_029_B_meta with status := .full }

/-- Sweeping Blow, red. -/
def UPR_030_R : CardDef :=
  { ashOnAttackEvent .onAttack UPR_030_R_meta with status := .full }

/-- Sweeping Blow, yellow. -/
def UPR_031_Y : CardDef :=
  { ashOnAttackEvent .onAttack UPR_031_Y_meta with status := .full }

/-- Sweeping Blow, blue. -/
def UPR_032_B : CardDef :=
  { ashOnAttackEvent .onAttack UPR_032_B_meta with status := .full }

/-- Offer a resource for two additional defense on this chain link. -/
def brothersInArms (base : CardDef) : CardDef :=
  WTR.draftCard base [.triggered .onDefend false none none {
    body := .mayPayResources .controller 1 (.grant .self_ (.addDefense (.const 2)) .thisChainLink) }]

/-- Vipox costs the hit hero one life per card in their hand. -/
def UPR_188_R : CardDef :=
  { WTR.draftCard UPR_188_R_meta [.triggered .onHitHero false none none {
    body := .prim (.loseLife .defendingHero (.handCount .defendingHero)) }] with status := .full }

/-- Brothers in Arms, red. -/
def UPR_203_R : CardDef :=
  { brothersInArms UPR_203_R_meta with status := .full }

/-- Brothers in Arms, yellow. -/
def UPR_204_Y : CardDef :=
  { brothersInArms UPR_204_Y_meta with status := .full }

/-- Brothers in Arms, blue. -/
def UPR_205_B : CardDef :=
  { brothersInArms UPR_205_B_meta with status := .full }

/-- Tome of Duplicity banishes one of two privately viewed cards, with conditional instant-speed play. -/
def UPR_168_B : CardDef :=
  let nonAttack : CardFilter := { types := [.action], excludeSubtypes := [.attack] }
  { WTR.draftCard UPR_168_B_meta [] (some {
      body := .prim (.lookDeckToBanish .controller 2 .any false
        (some { duration := .thisTurn, asInstant := true, filter := nonAttack })) }) with status := .full }

/-- Blaze Headlong gains Go Again when a different red card was played this turn. -/
def UPR_092_R : CardDef :=
  { WTR.draftCard UPR_092_R_meta [
    .static_ (some (.playedOtherColorThisTurn .red)) .self_ (.grantKeyword .goAgain)
    ] with status := .full }

/-- Breaking Point destroys the hit hero's arsenal when played as the fourth or later link. -/
def UPR_093_R : CardDef :=
  { WTR.draftCard UPR_093_R_meta [.triggered .onHitHero false none (some (.chainLinkAtLeast 4)) {
    body := .prim (.destroyArsenal .defendingHero) }] with status := .full }

/-- Lava Burst gains power when played as the fourth or later link. -/
def UPR_098_R : CardDef :=
  { WTR.draftCard UPR_098_R_meta [
    .static_ (some (.chainLinkAtLeast 4)) .self_ (.addPower (.const 3))
    ] with status := .full }

/-- Searing Touch deals damage to a living target when it attacks as the fourth or later link. -/
def UPR_099_R : CardDef :=
  { WTR.draftCard UPR_099_R_meta [.triggered .onAttack false none (some (.chainLinkAtLeast 4)) {
      targets := [{ kind := .livingCard }]
      body := .prim (.dealDamageToLiving .generic (.slot 0) (.const 2)) } ] with status := .full }

/-- Dromai rewards red pitches and enables Go Again for her Dragon attacks after a red card play. -/
def ashArtist (base : CardDef) : CardDef :=
  WTR.draftCard base [
    .triggered (.onControlledPitch { color := some .red }) false none none {
      body := .prim (.createToken .controller UPR_043_meta.id 1) },
    .static_ (some (.playedColorThisTurn .red)) (.allAttacks { subtypes := [.dragon] })
      (.grantKeyword .goAgain) ]

/-- Dromai, Ash Artist. -/
def UPR_001 : CardDef := { ashArtist UPR_001_meta with status := .full }

/-- Young Dromai. -/
def UPR_002 : CardDef := { ashArtist UPR_002_meta with status := .full }

/-- Storm of Sandikai lets each matching Dragon ally attack once in a turn. -/
def UPR_003 : CardDef :=
  { WTR.draftCard UPR_003_meta [
    .static_ none .self_ (.grantAllyAttack { subtypes := [.dragon, .ally] } 0) ] with status := .full }

/-- The printed Ash token grants Phantasm while underneath another permanent. -/
def UPR_043 : CardDef :=
  { WTR.draftCard UPR_043_meta [
    .static_ none .self_ (.materialKeyword .phantasm) ] with status := .full }

/-- Transform up to the printed number of Ash permanents into Aether Ashwings. -/
def transformAsh (amount : Nat) : Effect :=
  .prim (.transformTokens { subtypes := [.ash] } UPR_042.id amount)

/-- Physical Ash grants Phantasm to top-cards that lack the affinity named on it. -/
def ashMaterial (base : CardDef) (affinity : String) : CardDef :=
  WTR.draftCard base [.static_ none .self_ (.materialKeywordUnlessNamed .phantasm affinity)]

/-- Skittering Sands targets an Ash and only buffs the Aether Ashwing made from it. -/
def skitteringSands (base : CardDef) (power : Int) : CardDef :=
  let ashFilter : CardFilter := { subtypes := [.ash] }
  WTR.draftCard base [] (some {
    targets := [{ kind := .permanent .controller, filter := ashFilter }]
    body := .prim (.transform (.targetedToken ashFilter UPR_042.id (.slot 0) power)) })

/-- Skittering Sands, red. -/
def UPR_036_R : CardDef := { skitteringSands UPR_036_R_meta 3 with status := .full }

/-- Skittering Sands, yellow. -/
def UPR_037_Y : CardDef := { skitteringSands UPR_037_Y_meta 2 with status := .full }

/-- Skittering Sands, blue. -/
def UPR_038_B : CardDef := { skitteringSands UPR_038_B_meta 1 with status := .full }

/-- An Invocation targets the material it will transform into its back-face permanent. -/
def invokeWithMaterial (base : CardDef) (material : CardFilter) (abilities : List Ability) : CardDef :=
  { base with
    front := { base.front with
      keywords := (.goAgain :: base.front.keywords).eraseDups
      playEffect := some {
        targets := [{ kind := .permanent .controller, filter := material }]
        body := .prim (.transform (.invocation material (.slot 0))) } }
    back := base.back.map (fun face => { face with abilities }) }

/-- Invoke a Dragon by selecting an Ash to use as the material for its back face. -/
def invokeDragon (base : CardDef) (abilities : List Ability) : CardDef :=
  invokeWithMaterial base { subtypes := [.ash] } abilities

/-- Dracona Optimai reveals three cards and deals arcane damage for each red card. -/
def UPR_006_R : CardDef :=
  { invokeDragon UPR_006_R_meta [
      .triggered .onAttackHero false none none {
        body := .prim (.revealDeckTop (.rewardCount 3 { color := some .red } (.damageHeroOrAlly .defendingHero 2))) } ]
    with status := .full }

/-- Tomeltai reveals two cards and weakens the attacked hero's equipment for each red card. -/
def UPR_007_R : CardDef :=
  { invokeDragon UPR_007_R_meta [
      .triggered .onAttackHero false none none {
        body := .prim (.revealDeckTop (.rewardCount 2 { color := some .red } (.weakenEquipment .defendingHero))) } ]
    with status := .full }

/-- Invoke Dominia, whose hero attack can banish a card after a matching reveal. -/
def UPR_008_R : CardDef :=
  { invokeDragon UPR_008_R_meta [
      .triggered .onAttackHero false none none {
        body := .prim (.revealDeckTop (.banishFromHandOnMatch .defendingHero { color := some .red })) } ]
    with status := .full }

/-- Azvolai can deal simultaneous arcane damage to up to two distinct living targets when it attacks. -/
def UPR_009_R : CardDef :=
  { invokeDragon UPR_009_R_meta [
      .triggered .onAttack false none none {
        targets := [{ kind := .livingCard false, minCount := 0, maxCount := some 2 }]
        body := .prim (.arcaneDamageToMany (.livingObjects 1)) } ]
    with status := .full }

/-- Invoke Cromai, whose attack and arena departure share a single use per turn. -/
def UPR_010_R : CardDef :=
  { invokeDragon UPR_010_R_meta [
      .triggered .onAttackOrLeaveArena true none none { body := .prim (.gainAP .controller (.const 1)) } ]
    with status := .full }

/-- Invoke Kyloria, who takes an item when it hits a hero or draws if it cannot. -/
def UPR_011_R : CardDef :=
  { invokeDragon UPR_011_R_meta [
      .triggered .onHitHero false none none {
        body := .prim (.transferPermanent .defendingHero .controller { subtypes := [.item] } true) } ]
    with status := .full }

/-- Invoke Miragai, whose first controlled Dragon attack of the turn cannot have Phantasm. -/
def UPR_012_R : CardDef :=
  { invokeDragon UPR_012_R_meta [
      .static_ none .self_ (.suppressPhantasmOnFirstAttack .dragon) ] with status := .full }

/-- Invoke Ouvia, whose Dragon can transform another Ash at entry and at turn start. -/
def UPR_014_R : CardDef :=
  { invokeDragon UPR_014_R_meta [
      .triggered .onEnterArena false none none { body := transformAsh 1 },
      .triggered .onStartOfTurn false none none { body := transformAsh 1 } ] with status := .full }

/-- Invoke Themai, whose Dragon restricts opposing card plays and activations on its controller's turn. -/
def UPR_015_R : CardDef :=
  { invokeDragon UPR_015_R_meta [
      .static_ none .self_ .prohibitOpposingAnnouncementsOnYourTurn ] with status := .full }

/-- Invoke Vynserakai, whose Dragon deals additional arcane damage when it hits a hero. -/
def UPR_016_R : CardDef :=
  { invokeDragon UPR_016_R_meta [
      .triggered .onHitHero false none none {
        body := .prim (.dealDamage .arcane .defendingHero (.const 3)) } ] with status := .full }

/-- Invoke Yendurai, whose endurance counter prevents damage to the Dragon. -/
def UPR_017_R : CardDef :=
  let card := invokeDragon UPR_017_R_meta [
    .static_ none .self_ (.preventOwnDamageWithCounter (.named "endurance") 3) ]
  { card with
    back := card.back.map (fun face => { face with entryCounters := [(.named "endurance", 1)] })
    status := .full }

/-- Spreading Flames grants power to Draconic attacks below the current Draconic link count. -/
def UPR_049_R : CardDef :=
  let draconic := Supertype.talent .draconic
  { WTR.draftCard UPR_049_R_meta [
      .static_ none .self_ (.addPowerBelowChainCount draconic 1) ]
    with status := .full }

/-- Brand with Cinderclaw grants Draconic to the next attack that enters this chain. -/
def brandWithCinderclaw (base : CardDef) : CardDef :=
  WTR.draftCard base [.triggered .onAttack false none none {
    body := .grant (.nextAttack .any) (.addSupertype (.talent .draconic)) .thisCombatChain }]

/-- Brand with Cinderclaw, red. -/
def UPR_060_R : CardDef := { brandWithCinderclaw UPR_060_R_meta with status := .full }

/-- Brand with Cinderclaw, yellow. -/
def UPR_061_Y : CardDef := { brandWithCinderclaw UPR_061_Y_meta with status := .full }

/-- Brand with Cinderclaw, blue. -/
def UPR_062_B : CardDef := { brandWithCinderclaw UPR_062_B_meta with status := .full }

/-- An attack converts a selected Ash on the printed trigger. -/
def transformAshOnAttack (base : CardDef) (trigger : Trigger) (createsAsh : Bool) : CardDef :=
  let transform := transformAsh 1
  let body := if createsAsh then Effect.seqL [.prim (.createToken .controller UPR_043.id 1), transform]
    else transform
  WTR.draftCard base [.triggered trigger false none none { body }]

/-- Create an Ash and then let the player choose how many Ash to transform. -/
def rakeEmbers (base : CardDef) (amount : Nat) : CardDef :=
  WTR.draftCard base [] (some { body := .seqL [
    .prim (.createToken .controller UPR_043.id 1), transformAsh amount ] })

/-- Billowing Mirage, red. -/
def UPR_018_R : CardDef := { transformAshOnAttack UPR_018_R_meta .onAttack false with status := .full }

/-- Billowing Mirage, yellow. -/
def UPR_019_Y : CardDef := { transformAshOnAttack UPR_019_Y_meta .onAttack false with status := .full }

/-- Billowing Mirage, blue. -/
def UPR_020_B : CardDef := { transformAshOnAttack UPR_020_B_meta .onAttack false with status := .full }

/-- Dustup, red. -/
def UPR_024_R : CardDef := { transformAshOnAttack UPR_024_R_meta .onHit true with status := .full }

/-- Dustup, yellow. -/
def UPR_025_Y : CardDef := { transformAshOnAttack UPR_025_Y_meta .onHit true with status := .full }

/-- Dustup, blue. -/
def UPR_026_B : CardDef := { transformAshOnAttack UPR_026_B_meta .onHit true with status := .full }

/-- Rake the Embers, red. -/
def UPR_033_R : CardDef := { rakeEmbers UPR_033_R_meta 3 with status := .full }

/-- Rake the Embers, yellow. -/
def UPR_034_Y : CardDef := { rakeEmbers UPR_034_Y_meta 2 with status := .full }

/-- Rake the Embers, blue. -/
def UPR_035_B : CardDef := { rakeEmbers UPR_035_B_meta 1 with status := .full }

/-- The next three qualifying paid Draconic cards receive a discount from the pitched gem. -/
def UPR_000_R : CardDef :=
  let cards : CardFilter := { supertypes := [.talent .draconic] }
  { WTR.draftCard UPR_000_R_meta [
      .triggered .onPitch false none none {
        body := .grant (.nextCardCosts cards 3) (.modifyCost (-1)) .thisTurn } ] with status := .full }

/-- Uprising strengthens each of the next four declared Draconic attacks. -/
def UPR_088_R : CardDef :=
  let attack : CardFilter := { supertypes := [.talent .draconic] }
  { WTR.draftCard UPR_088_R_meta [] (some {
      body := .grant (.nextAttacks attack 4) (.addPower (.const 1)) .thisTurn }) with status := .full }

/-- Transmogrify, red. -/
def UPR_155_R : CardDef :=
  { WTR.illusionistAttackPreparation UPR_155_R_meta (.nextPlayedCardBasePower 8) with status := .full }

/-- Transmogrify, yellow. -/
def UPR_156_Y : CardDef :=
  { WTR.illusionistAttackPreparation UPR_156_Y_meta (.nextPlayedCardBasePower 7) with status := .full }

/-- Transmogrify, blue. -/
def UPR_157_B : CardDef :=
  { WTR.illusionistAttackPreparation UPR_157_B_meta (.nextPlayedCardBasePower 6) with status := .full }

/-- Waning Moon reads the activating player's turn at resolution and damages the declared hero. -/
def UPR_165 : CardDef :=
  let bolt (amount : Nat) := Effect.prim (.dealDamage .arcane (.ownerOfSlot 0) (.const (Int.ofNat amount)))
  { WTR.draftCard UPR_165_meta [
      .activated .instant true { resources := 2 } [] (some .nonAttackActionPlayedThisTurn) false {
        targets := [{ kind := .hero }]
        body := .ifThen .opposingTurn (bolt 3) (bolt 2) } ]
    with status := .full }

/-- The adult Iyslander from Uprising. -/
def UPR_102 : CardDef := { FabCards.EVR.iyslander UPR_102_meta with status := .full }

/-- Oasis Respite shields a chosen hero and can offer them life when they are alone at the lowest total. -/
def oasisRespite (base : CardDef) (amount : Nat) : CardDef :=
  WTR.draftCard base [] (some {
    targets := [{ kind := .hero }]
    body := .prim (.shieldDamageFromChosenSource (.ownerOfSlot 0) amount true) })

/-- Oasis Respite, red. -/
def UPR_221_R : CardDef := { oasisRespite UPR_221_R_meta 4 with status := .full }

/-- Oasis Respite, yellow. -/
def UPR_222_Y : CardDef := { oasisRespite UPR_222_Y_meta 3 with status := .full }

/-- Oasis Respite, blue. -/
def UPR_223_B : CardDef := { oasisRespite UPR_223_B_meta 2 with status := .full }

/-- Sash of Sandikai refunds one resource after the controller has played a red card. -/
def UPR_085 : CardDef :=
  { WTR.draftCard UPR_085_meta [
    .activated .instant false {} [{ cost := .destroySelf }] (some (.playedColorThisTurn .red)) false
      { body := .prim (.gainResource .controller (.const 1)) }] with status := .full }

/-- Spellfire Cloak refunds one resource when sacrificed on another player’s turn. -/
def UPR_167 : CardDef :=
  { WTR.draftCard UPR_167_meta [
    .activated .instant false {} [{ cost := .destroySelf }] (some .opposingTurn) false
      { body := .prim (.gainResource .controller (.const 1)) }] with status := .full }

/-- Rapid Reflex boosts a zero-cost attack action card on the active link. -/
def rapidReflex (base : CardDef) (bonus : Int) : CardDef :=
  WTR.draftCard base [] (some {
    targets := [{ kind := .attackAction, filter := { maxCost := some 0 } }]
    body := .grant (.obj (.slot 0)) (.addPower (.const bonus)) .thisChainLink })

/-- Rapid Reflex, red. -/
def UPR_162_R : CardDef := { rapidReflex UPR_162_R_meta 3 with status := .full }

/-- Rapid Reflex, yellow. -/
def UPR_163_Y : CardDef := { rapidReflex UPR_163_Y_meta 2 with status := .full }

/-- Rapid Reflex, blue. -/
def UPR_164_B : CardDef := { rapidReflex UPR_164_B_meta 1 with status := .full }

/-- Sift exchanges a selected number of hand cards with cards from the top of the deck. -/
def sift (base : CardDef) (maximum : Nat) : CardDef :=
  WTR.draftCard base [] (some { body := .prim (.cycleHandOnDeckBottom maximum) })

/-- Sift, red. -/
def UPR_197_R : CardDef := { sift UPR_197_R_meta 4 with status := .full }

/-- Sift, yellow. -/
def UPR_198_Y : CardDef := { sift UPR_198_Y_meta 3 with status := .full }

/-- Sift, blue. -/
def UPR_199_B : CardDef := { sift UPR_199_B_meta 2 with status := .full }

/-- Sand Cover grants temporary Ward to any Ash its controller controls. -/
def sandCover (base : CardDef) (ward : Nat) : CardDef :=
  WTR.draftCard base [] (some {
    targets := [{ kind := .permanent .controller, filter := { subtypes := [.ash] } }]
    body := .grant (.obj (.slot 0)) (.grantKeyword (.ward ward)) .thisTurn })

/-- Sand Cover, red. -/
def UPR_039_R : CardDef := { sandCover UPR_039_R_meta 4 with status := .full }

/-- Sand Cover, yellow. -/
def UPR_040_Y : CardDef := { sandCover UPR_040_Y_meta 3 with status := .full }

/-- Sand Cover, blue. -/
def UPR_041_B : CardDef := { sandCover UPR_041_B_meta 2 with status := .full }

/-- The current number of chain links controlled by the Draconic effect's controller. -/
def draconicLinkCount : NumExpr := .chainLinksWithSupertype (.talent .draconic)

/-- When this hits, resolve an effect that uses the controller's actual open chain. -/
def draconicHit (base : CardDef) (reward : Prim) : CardDef :=
  WTR.draftCard base [.triggered .onHit false none none { body := .prim reward }]

/-- Engulfing Flamewave, red. -/
def UPR_051_R : CardDef :=
  { draconicHit UPR_051_R_meta (.revealTopAttackForPlay draconicLinkCount) with status := .full }

/-- Engulfing Flamewave, yellow. -/
def UPR_052_Y : CardDef :=
  { draconicHit UPR_052_Y_meta (.revealTopAttackForPlay draconicLinkCount) with status := .full }

/-- Engulfing Flamewave, blue. -/
def UPR_053_B : CardDef :=
  { draconicHit UPR_053_B_meta (.revealTopAttackForPlay draconicLinkCount) with status := .full }

/-- Mounting Anger, red. -/
def UPR_054_R : CardDef :=
  { draconicHit UPR_054_R_meta (.banishHandAttackForPlay draconicLinkCount (.power 1)) with status := .full }

/-- Mounting Anger, yellow. -/
def UPR_055_Y : CardDef :=
  { draconicHit UPR_055_Y_meta (.banishHandAttackForPlay draconicLinkCount (.power 1)) with status := .full }

/-- Mounting Anger, blue. -/
def UPR_056_B : CardDef :=
  { draconicHit UPR_056_B_meta (.banishHandAttackForPlay draconicLinkCount (.power 1)) with status := .full }

/-- Phoenix Flame's name, including other printings of the same card. -/
def phoenixFlame : CardFilter := { nameIn := ["Phoenix Flame"] }

/-- Both versions of Fai can set aside a Flame and recover one with a live chain-link discount. -/
def fai (base : CardDef) : CardDef :=
  { WTR.draftCard base [
      .activated .instant true { resources := 3 } [] none false {
        activationDiscountPerChainLink := some (.talent .draconic, 1)
        body := .prim (.recoverGraveyardCard phoenixFlame false) } ] with
    startingGraveyardCard := some phoenixFlame }

/-- Fai, Rising Rebellion. -/
def UPR_044 : CardDef := { fai UPR_044_meta with status := .full }

/-- Fai, the young hero. -/
def UPR_045 : CardDef := { fai UPR_045_meta with status := .full }

/-- Rise from the Ashes prepares a matching attack and optionally recovers a Phoenix Flame. -/
def riseFromAshes (base : CardDef) (amount : Int) : CardDef :=
  let attack := { CardFilter.attackAction with anySupertypes := [.talent .draconic, .class_ .ninja] }
  WTR.draftCard base [] (some { body := .seqL [
    .grant (.nextCardPlayed attack) (.addPower (.const amount)) .thisTurn,
    .prim (.recoverGraveyardCard phoenixFlame true)] })

/-- Rise from the Ashes, red. -/
def UPR_057_R : CardDef := { riseFromAshes UPR_057_R_meta 3 with status := .full }

/-- Rise from the Ashes, yellow. -/
def UPR_058_Y : CardDef := { riseFromAshes UPR_058_Y_meta 2 with status := .full }

/-- Rise from the Ashes, blue. -/
def UPR_059_B : CardDef := { riseFromAshes UPR_059_B_meta 1 with status := .full }

/-- Rising Resentment, red. -/
def UPR_075_R : CardDef :=
  { draconicHit UPR_075_R_meta (.banishHandAttackForPlay draconicLinkCount (.resourceDiscount 1)) with status := .full }

/-- Rising Resentment, yellow. -/
def UPR_076_Y : CardDef :=
  { draconicHit UPR_076_Y_meta (.banishHandAttackForPlay draconicLinkCount (.resourceDiscount 1)) with status := .full }

/-- Rising Resentment, blue. -/
def UPR_077_B : CardDef :=
  { draconicHit UPR_077_B_meta (.banishHandAttackForPlay draconicLinkCount (.resourceDiscount 1)) with status := .full }

/-- Soaring Strike, red. -/
def UPR_081_R : CardDef :=
  { draconicHit UPR_081_R_meta (.banishHandAttackForPlay draconicLinkCount (.keyword .goAgain)) with status := .full }

/-- Soaring Strike, yellow. -/
def UPR_082_Y : CardDef :=
  { draconicHit UPR_082_Y_meta (.banishHandAttackForPlay draconicLinkCount (.keyword .goAgain)) with status := .full }

/-- Soaring Strike, blue. -/
def UPR_083_B : CardDef :=
  { draconicHit UPR_083_B_meta (.banishHandAttackForPlay draconicLinkCount (.keyword .goAgain)) with status := .full }

/-- Heat Wave strengthens every Phoenix Flame its controller controls this turn. -/
def UPR_047 : CardDef :=
  { WTR.draftCard UPR_047_meta [.activated .instant false {} [{ cost := .destroySelf }] none false {
    body := .grant (.allMatching .controller phoenixFlame) (.addPower (.const 1)) .thisTurn }]
    with status := .full }

/-- Flamescale Furnace pays according to the red cards actually in pitch at resolution. -/
def UPR_084 : CardDef :=
  { WTR.draftCard UPR_084_meta [.activated .instant true { resources := 1 } []
      (some (.playedColorThisTurn .red)) false {
    body := .prim (.gainResource .controller (.zoneCountPlus .controller .pitch { color := some .red } 0)) }]
    with status := .full }

/-- Flameborn Retribution can recover a Phoenix Flame after its controller took damage. -/
def UPR_095_R : CardDef :=
  { WTR.draftCard UPR_095_R_meta [.triggered .onDefend false none (some .tookDamageThisTurn) {
    body := .prim (.recoverGraveyardCard phoenixFlame true) }] with status := .full }

/-- Flamecall Awakening optionally searches for Phoenix Flame after another red card. -/
def UPR_096_R : CardDef :=
  { WTR.draftCard UPR_096_R_meta [.triggered .onAttack false none (some (.playedOtherColorThisTurn .red)) {
    body := .may (.prim (.searchDeck .controller phoenixFlame (some 1) .hand true none)) .nop }]
    with status := .full }

/-- Inflame optionally recovers Phoenix Flame after another red card. -/
def UPR_097_R : CardDef :=
  { WTR.draftCard UPR_097_R_meta [.triggered .onAttack false none (some (.playedOtherColorThisTurn .red)) {
    body := .prim (.recoverGraveyardCard phoenixFlame true) }] with status := .full }

/-- Stoke the Flames gets Go Again only after its hit effect returns a Phoenix Flame. -/
def UPR_100_R : CardDef :=
  { draconicHit UPR_100_R_meta (.recoverGraveyardCard phoenixFlame true (some .goAgain)) with status := .full }

/-- Burn Away can banish Phoenix Flame as an additional play cost to gain power and Go Again. -/
def UPR_094_R : CardDef :=
  let phoenix : CardFilter := { nameIn := ["Phoenix Flame"] }
  let reward : Effect := .seqL [
    .grant .self_ (.addPower (.const 2)) .thisChainLink,
    .grant .self_ (.grantKeyword .goAgain) .thisChainLink]
  { WTR.draftCard UPR_094_R_meta [] (some {
      extraCosts := [{ cost := .banishFromGraveyard phoenix 1, optional := true }]
      body := .ifThen .additionalCostPaid reward .nop }) with status := .full }

/-- Coronet Peak puts the resource-or-discard choice to the declared hero. -/
def UPR_136 : CardDef :=
  let target := PlayerRef.ownerOfSlot 0
  { WTR.draftCard UPR_136_meta [
      .activated .action false { actionPoints := 1, resources := 3 } [] none false {
        targets := [{ kind := .hero }]
        body := .unlessPayResources target 1 (.prim (.discardChoice target .any (.const 1))) }]
    with status := .full }

/-- Pay for a shield against one source, then destroy the equipment at the end of the turn. -/
def chosenSourceShieldEquipment (base : CardDef) : CardDef :=
  WTR.draftCard base [
    .activated .instant false { resources := 2 } [] none false {
      body := .seqL [.prim (.shieldDamageFromChosenSource .controller 1 false), .prim .destroySelfAtEndPhase] }]

/-- Helio's Mitre. -/
def UPR_183 : CardDef := { chosenSourceShieldEquipment UPR_183_meta with status := .full }

/-- Flex may spend two resources on attack or defense for a power bonus. -/
def flex (base : CardDef) : CardDef :=
  let power := Effect.grant .self_ (.addPower (.const 2)) .thisTurn
  let pay := Effect.mayPayResources .controller 2 power
  WTR.draftCard base [
    .triggered .onAttack false none none { body := pay },
    .triggered .onDefend false none none { body := pay }]

/-- Strategic Planning moves a selected graveyard card and schedules a draw in the current end phase. -/
def strategicPlanning (base : CardDef) (maxCost : Nat) : CardDef :=
  let filter : CardFilter := { types := [.action], maxCost := some maxCost }
  WTR.draftCard base [] (some { body := .seqL [
    .prim (.putFromAnyGraveyardOnBottom filter),
    .onPlayerEndPhase .turnPlayer (.prim (.draw .controller (.const 1))) ] })

/-- Flex, red. -/
def UPR_191_R : CardDef := { flex UPR_191_R_meta with status := .full }

/-- Flex, yellow. -/
def UPR_192_Y : CardDef := { flex UPR_192_Y_meta with status := .full }

/-- Flex, blue. -/
def UPR_193_B : CardDef := { flex UPR_193_B_meta with status := .full }

/-- Strategic Planning, red. -/
def UPR_200_R : CardDef := { strategicPlanning UPR_200_R_meta 2 with status := .full }

/-- Strategic Planning, yellow. -/
def UPR_201_Y : CardDef := { strategicPlanning UPR_201_Y_meta 1 with status := .full }

/-- Strategic Planning, blue. -/
def UPR_202_B : CardDef := { strategicPlanning UPR_202_B_meta 0 with status := .full }

/-- Phoenix Form's three thresholds follow the live Phoenix Flame cards its player controls. -/
def UPR_048_R : CardDef :=
  let controls := Condition.controlledNamedCardsGe "Phoenix Flame"
  { WTR.draftCard UPR_048_R_meta [
    .static_ (some (controls 1)) .self_ (.grantKeyword .goAgain),
    .static_ (some (controls 2)) .self_ (.addPower (.const 2)),
    .triggered .onHitHero false none (some (controls 3)) {
      body := .prim (.draw .controller (.const 3)) } ] with status := .full }

/-- Red Hot reveals cards for each controlled Draconic link and damages its declared target. -/
def UPR_090_R : CardDef :=
  let body : Effect := .prim (.revealDeckTop (.damageTargetThenShuffle draconicLinkCount
    { color := some .red } .generic (.inl (.slot 0))))
  { WTR.draftCard UPR_090_R_meta [
      .triggered .onAttack false none (some (.chainLinkAtLeast 4))
        { targets := [{ kind := .livingCard }], body } ] with status := .full }

/-- Rise Up has Dominate and live Phoenix Flame power at link four or later. -/
def UPR_091_R : CardDef :=
  { WTR.draftCard UPR_091_R_meta [
    .static_ (some (.chainLinkAtLeast 4)) .self_ (.grantKeyword .dominate),
    .static_ (some (.chainLinkAtLeast 4)) .self_ (.addPower (.controlledCardsNamed "Phoenix Flame" 2)) ]
    with status := .full }

/-- Tide Flippers grants Go Again to a public attack action with at most two base power. -/
def UPR_159 : CardDef :=
  { WTR.draftCard UPR_159_meta [
    .activated .attackReaction false {} [{ cost := .destroySelf }] none false {
      targets := [{ kind := .attackAction, filter := { maxPower := some 2 } }]
      body := .grant (.obj (.slot 0)) (.grantKeyword .goAgain) .thisChainLink } ] with status := .full }

/-- Take the Tempo checks the whole chain's hit count and gives qualifying attacks extended permission. -/
def UPR_161_R : CardDef :=
  { WTR.draftCard UPR_161_R_meta [.triggered .onHit false none (some (.chainHitsAtLeast 3)) {
    body := .prim (.banishTopWithPlayPermission .attackAction .untilEndOfNextTurn) } ]
    with status := .full }

/-- Silken Form sacrifices itself to transform an Ash declared as its target. -/
def UPR_004 : CardDef :=
  let ash : CardFilter := { subtypes := [.ash] }
  { WTR.draftCard UPR_004_meta [.activated .instant false {} [{ cost := .destroySelf }] none false {
    targets := [{ kind := .permanent .controller, filter := ash }]
    requiresValidObjectTarget := true
    body := .prim (.transform (.targetedToken ash UPR_042.id (.slot 0) 0)) }] with status := .full }

/-- Nekria loses one life to a permanent counter and creates Ash for each qualifying damage event. -/
def UPR_013_R : CardDef :=
  { invokeDragon UPR_013_R_meta [
    .triggered .onThisDealsOrReceivesDamage false none none {
      body := .seqL [.prim .resolveDecay, .prim (.createToken .controller UPR_043.id 1)] } ] with status := .full }

/-- That All You Got? checks the power of the defended attack at combat-chain close. -/
def UPR_189_Y : CardDef :=
  { WTR.draftCard UPR_189_Y_meta [.triggered (.onChainCloseDefendingPowerAtMost 2) false none none {
    body := .prim (.draw .controller (.const 1)) }] with status := .full }

/-- Liquefy gives the selected attack equipment damage when the reaction was paid on link four or later. -/
def UPR_087_R : CardDef :=
  let reward := Effect.prim (.destroyCards .defendingHero (.weakenEquipment 1))
  { WTR.draftCard UPR_087_R_meta [] (some {
    targets := [{ kind := .attackOnChainOrQueue, filter := .attackAction }]
    requiresValidObjectTarget := true
    body := .ifThen (.playedAtChainLinkAtLeast 4)
      (.grant (.obj (.slot 0)) (.grantTrigger .onHitHero none reward) .thisChainLink) .nop })
    with status := .full }

/-- Conduit of Frostburn gives the next played arcane card a trigger against frozen arsenal cards. -/
def UPR_125 : CardDef :=
  { WTR.draftCard UPR_125_meta [
    .activated .instant false {} [{ cost := .destroySelf }] none false {
      body := .grant (.player .controller) .nextArcaneCardDestroysFrozenArsenal .thisTurn } ]
    with status := .full }

/-- Frost Hex gives each controlled Frostbite its own end-phase arcane damage ability. -/
def UPR_126_B : CardDef :=
  { WTR.draftCard UPR_126_B_meta [
    .static_ none .self_ (.endPhaseDamageFromControlledPermanents
      { nameIn := ["Frostbite"], types := [.token] } 1) ] with status := .full }

/-- Hypothermia suppresses acquired attack Go Again until the afflicted hero's end phase. -/
def UPR_139_B : CardDef :=
  { WTR.draftCard UPR_139_B_meta [
    .static_ none .self_ .denyAttackGainedGoAgain,
    .triggered .onStartOfEndPhase false none none { body := .prim (.destroy .self_) } ]
    with status := .full }

/-- Fog Down applies to all non-attack action cards until this aura leaves the arena. -/
def UPR_190_Y : CardDef :=
  { WTR.draftCard UPR_190_Y_meta [
    .static_ none .self_ .denyNonAttackActionGoAgain,
    .triggered .onStartOfActionPhase false none none { body := .prim (.destroy .self_) } ]
    with status := .full }

/-- Burn Them All makes a controlled Dragon deal arcane damage on its first qualifying attack. -/
def UPR_005_R : CardDef :=
  { WTR.draftCard UPR_005_R_meta [
    .triggered (.onControlledAttackWithSubtype .dragon) true none none {
      body := .prim (.dealArcaneDamageToOpponents 1) },
    WTR.graveyardMaintenance (.named "raze") { color := some .red } ] with status := .full }

/-- Rewind returns an unresolved non-attack action to its owner and grants that hero an action point. -/
def UPR_169_B : CardDef :=
  { WTR.draftCard UPR_169_B_meta [] (some {
      targets := [{ kind := .stackCard, filter := { types := [.action], excludeSubtypes := [.attack] } }]
      requiresValidObjectTarget := true
      body := .seqL [
        .prim (.moveCard (.slot 0) .hand .top false),
        .prim (.gainAP (.ownerOfSlot 0) (.const 1)) ] })
    with status := .full }

/-- Combustion Point strengthens the attack and can banish a defender below the live Draconic link count. -/
def UPR_050_R : CardDef :=
  let draconic := Supertype.talent .draconic
  let filter := { CardFilter.attackAction with anySupertypes := [draconic, .class_ .ninja] }
  { WTR.draftCard UPR_050_R_meta [] (some {
      targets := [{ kind := .anyAttack, filter }]
      body := .seqL [
        .grant (.obj (.slot 0)) (.addPower (.const 1)) .thisChainLink,
        .prim (.chooseDefendingCardMove (.banishBelowChainLinks draconic) .nonEquipment) ] }) with status := .full }

/-- Silent Stilettos can trade three resources and itself for an action point after a relevant death. -/
def UPR_152 : CardDef :=
  let reward := Effect.seqL [.prim (.destroy .self_), .prim (.gainAP .controller (.const 1))]
  let body := Effect.mayPayResources .controller 3 reward
  { WTR.draftCard UPR_152_meta [
      .triggered .onControlledAttackingAllyDies false none none { body },
      .triggered .onControlledAttackActionDestroyedByPhantasm false none none { body } ] with status := .full }

/-- Ghostly Touch captures each Illusionist attack destroyed by Phantasm as a haunt counter. -/
def UPR_151 : CardDef :=
  let haunt := CounterKind.named "haunt"
  { WTR.draftCard UPR_151_meta [
    .triggered .onControlledIllusionistAttackDestroyedByPhantasm false none none
      { body := .prim (.addCounter .self_ haunt (.const 1)) },
    .activated .action true { actionPoints := 1 } [{ cost := .removeCounters haunt 1 }] none true
      { body := .prim (.transform (.animateEquipmentAsAlly haunt .illusionist 3)) } ] with status := .full }

/-- Frightmare requires an Illusionist attack action lost to Phantasm earlier that turn. -/
def UPR_153_R : CardDef :=
  { UPR_153_R_meta with
    front := { UPR_153_R_meta.front with playRequirement := some .illusionistAttackDestroyedByPhantasmThisTurn }
    status := .full }

/-- The second attack action played with two or less base power has +1 and unpreventable damage. -/
def UPR_158 : CardDef :=
  { WTR.draftCard UPR_158_meta [
    .static_ none .self_ (.unpreventableAttackActionByBasePower 2 2 1) ] with status := .full }

/-- The first arcane damage Alluvion prevents can add energy, which discounts the next Staff ability. -/
def UPR_166 : CardDef :=
  let counter := Effect.prim (.addCounter .self_ .energy (.const 1))
  { WTR.draftCard UPR_166_meta [
    .triggered .onPreventArcaneDamage true none none {
      body := .ifThen (.sourceCounterLt .energy 4) (.may counter .nop) .nop },
    .activated .instant false {} [{ cost := .removeCounters .energy 2 }] none false {
      body := .grant (.player .controller) (.discountNextActivationSubtype .staff 3) .thisTurn } ]
    with status := .full }

/-- Double Strike can be replayed on its open chain without its own resolution trigger. -/
def UPR_160_R : CardDef :=
  { WTR.draftCard UPR_160_R_meta [.triggered .onChainLinkResolves false none (some .sourceAttacking) {
      body := .prim (.banishCardToPlay .self_ .thisCombatChain false (some 0)) }] with status := .full }

/-- The physical invocation placeholder has no separate play or card-pool role. -/
def UPR_225 : CardDef := { UPR_225_meta with status := .full }

/-- Semblance negates Phantasm triggers and suppresses the keyword for the chosen attack. -/
def UPR_154_B : CardDef :=
  let illusionist : CardFilter := { supertypes := [.class_ .illusionist] }
  let effect : EffectDef := {
    targets := [{ kind := .controlledAttackOnChainOrQueue, filter := illusionist }]
    requiresValidObjectTarget := true
    body := .seqL [
      .prim (.phantasmOperation (.negate (.slot 0))),
      .grant (.obj (.slot 0)) (.denyAttackKeyword .phantasm) .thisCombatChain ] }
  { UPR_154_B_meta with front := { UPR_154_B_meta.front with playEffect := some effect }, status := .full }

/-- Card definitions with behavior available in the simulation database. -/
def overrides : List CardDef :=
  [UPR_050_R, UPR_086_R, UPR_138_B, UPR_151, UPR_152, UPR_153_R, UPR_154_B, UPR_158, UPR_160_R, UPR_166, UPR_005_R,
  UPR_004, UPR_013_R, UPR_087_R, UPR_125, UPR_126_B, UPR_139_B, UPR_189_Y, UPR_190_Y,
  UPR_161_R,
  UPR_048_R, UPR_090_R, UPR_091_R, UPR_159,
  UPR_102,
  UPR_094_R, UPR_136, UPR_183, UPR_191_R, UPR_192_Y, UPR_193_B,
  UPR_200_R, UPR_201_Y, UPR_202_B,
  UPR_104_R, UPR_105_R, UPR_106_R, UPR_107_Y, UPR_108_B, UPR_109_B, UPR_110_R, UPR_111_Y, UPR_112_B,
  UPR_140_B, UPR_141_R, UPR_142_Y, UPR_143_B,
  UPR_116_R, UPR_117_Y, UPR_118_B, UPR_119_R, UPR_120_Y, UPR_121_B, UPR_137, UPR_147_R, UPR_148_Y, UPR_149_B,
  UPR_113_R, UPR_114_Y, UPR_115_B, UPR_122_R, UPR_123_Y, UPR_124_B, UPR_170_R, UPR_171_Y, UPR_172_B,
  UPR_221_R, UPR_222_Y, UPR_223_B,
  UPR_039_R, UPR_040_Y, UPR_041_B,
  UPR_051_R, UPR_052_Y, UPR_053_B, UPR_054_R, UPR_055_Y, UPR_056_B, UPR_057_R, UPR_058_Y, UPR_059_B,
  UPR_075_R, UPR_076_Y, UPR_077_B, UPR_081_R, UPR_082_Y, UPR_083_B,
  UPR_047, UPR_084, UPR_095_R, UPR_096_R, UPR_097_R, UPR_100_R,
  UPR_085, UPR_167, UPR_162_R, UPR_163_Y, UPR_164_B, UPR_197_R, UPR_198_Y, UPR_199_B,
  UPR_165,
  UPR_155_R, UPR_156_Y, UPR_157_B,
  UPR_000_R, UPR_088_R, UPR_099_R,
  UPR_043, UPR_018_R, UPR_019_Y, UPR_020_B, UPR_024_R, UPR_025_Y, UPR_026_B, UPR_033_R, UPR_034_Y, UPR_035_B,
  UPR_001, UPR_002, UPR_003, UPR_006_R, UPR_007_R, UPR_008_R, UPR_009_R, UPR_010_R, UPR_011_R, UPR_012_R,
  UPR_014_R, UPR_015_R,
  UPR_016_R, UPR_017_R,
  UPR_036_R, UPR_037_Y, UPR_038_B, UPR_049_R, UPR_060_R, UPR_061_Y, UPR_062_B,
  UPR_092_R, UPR_093_R, UPR_098_R,
  UPR_168_B, UPR_169_B,
  UPR_188_R, UPR_203_R, UPR_204_Y, UPR_205_B,
  UPR_021_R, UPR_022_Y, UPR_023_B,
  UPR_027_R, UPR_028_Y, UPR_029_B,
  UPR_030_R, UPR_031_Y, UPR_032_B,
  UPR_218_R, UPR_219_Y, UPR_220_B,
  UPR_044, UPR_045, UPR_046, UPR_063_R, UPR_064_Y, UPR_065_B, UPR_069_R, UPR_070_Y, UPR_071_B,
  UPR_089_R, UPR_101_R, UPR_194_R, UPR_195_Y, UPR_196_B,
   UPR_182, UPR_176_R, UPR_177_Y, UPR_178_B, UPR_179_R, UPR_180_Y, UPR_181_B, UPR_212_R, UPR_213_Y, UPR_214_B, UPR_042, UPR_066_R, UPR_067_Y, UPR_068_B,
   UPR_072_R, UPR_073_Y, UPR_074_B,
   UPR_078_R, UPR_079_Y, UPR_080_B,
   UPR_127_R, UPR_128_Y, UPR_129_B,
   UPR_130_R, UPR_131_Y, UPR_132_B,
   UPR_133_R, UPR_134_Y, UPR_135_B,
   UPR_144_R, UPR_145_Y, UPR_146_B, UPR_173_R, UPR_174_Y, UPR_175_B,
   UPR_184, UPR_185, UPR_186, UPR_187_R,
   UPR_206_R, UPR_207_Y, UPR_208_B, UPR_215_R, UPR_216_Y, UPR_217_B, UPR_225]

/-- Logical cards introduced in Uprising or its launch decks. -/
def uprCards : List CardDef :=
  Meta.allMeta.map fun base => (overrides.find? (fun card => card.id == base.id)).getD base

end FabCards.UPR

end

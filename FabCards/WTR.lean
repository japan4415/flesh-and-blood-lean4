module

public import FabCards.WTR.Meta

/-!
# Welcome to Rathe (WTR) card definitions and IR transcriptions

Handwritten effect IR transcriptions (`status := .drafted`) overlaid on top of the
auto-generated metadata in `FabCards.WTR.Meta` (docs/card-data.md §4.1-4.2).
All 226 logical cards of WTR are included in `wtrCards`; cards not yet transcribed
retain their generated `.todo` metadata.
-/

@[expose] public section

namespace FabCards.WTR

open Fab
open FabCards.WTR.Meta

/-- Equipment that is destroyed to add a card from hand or arsenal as a defender. -/
def defendWithHeldCardEquipment (card : CardDef) (origin : ZoneRef) (filter : CardFilter) : CardDef :=
  { card with front := { card.front with abilities := [
    .activated .defenseReaction false {} [{ cost := .destroySelf }] none false {
      body := .prim (.chooseDefendingCardMove (.joinFrom origin) filter) }] } }

/-- Attach abilities and an optional play effect to a generated card, marking it `.drafted`. -/
def draftCard (base : CardDef) (abilities : List Ability := [])
    (playEffect : Option EffectDef := none) : CardDef :=
  { base with
    front := { base.front with abilities := abilities, playEffect := playEffect }
    status := .drafted }

/-- Spend an action point to equip this modular card to a different empty armor slot. -/
def modularEquipmentAction (allowOpponent : Bool := false) : Ability :=
  .activated .action false { actionPoints := 1 } [] none false {
    body := .prim (.equipmentOperation (.moveModular allowOpponent)) }

/-- A play effect that awards a token if it prevents damage from the next event. -/
def preventionRewardCard (base : CardDef) (amount : Nat) (token : CardId) : CardDef :=
  draftCard base [] (some {
    body := .prim (.preventDamageOnce .controller (.const amount) none (some token)) })

/-- Add an upkeep counter and keep the permanent by banishing one matching card per counter. -/
def graveyardMaintenance (counter : CounterKind) (filter : CardFilter) : Ability :=
  .triggered .onStartOfEndPhase false none none {
    body := .ifThen .sourceInstalledPermanent (.seqL [
      .prim (.addCounter .self_ counter (.const 1)),
      .prim (.payCounterMaintenance (.graveyard counter filter)) ]) .nop }

/-- Mark a vanilla or keyword-only card (no additional text abilities) as `.drafted`. -/
def draftVanilla (base : CardDef) : CardDef :=
  { base with status := .drafted }

/-- Choose on resolution whether this attack gains power or Go Again. -/
def powerOrGoAgain (amount : Int) : Effect :=
  .chooseOne (EffectList.ofList [
    .grant .self_ (.addPower (.const amount)) .thisChainLink,
    .grant .self_ (.grantKeyword .goAgain) .thisChainLink ])

/-- Condition that the hero currently controls a token with any supplied name. -/
def controlsNamedToken (names : List String) : Condition :=
  .controlledPermanentCountGe { types := [.token], nameIn := names } 1

/-- A defense bonus that lasts as long as the controller has the indicated tokens. -/
def tokenDefense (condition : Condition) (amount : Int) : Ability :=
  .static_ (some condition) .self_ (.addDefense (.const amount))

/-- Helper: standard weapon attack activated ability (`Once per Turn Action - {r}: Attack`). -/
def weaponAttackAbility (resCost : Nat) : Ability :=
  .activated .action true { actionPoints := 1, resources := resCost } [] none false
    { body := .prim .weaponAttack }

/-- Helper: filter for cards with power `≥ 6` (Brute threshold). -/
def power6Filter : CardFilter := { minPower := some 6 }

/-- Draw, then check the actual randomly discarded card for at least six power. -/
def drawAndCheckRandomDiscard (onSixPower : Effect) : Effect :=
  .seqL [
    .prim (.draw .controller (.const 1)),
    .ifThen (.zoneCountGe .controller .hand .any 2) (.prim (.shuffleZone .controller .hand)) .nop,
    .discardTopOfHand .controller power6Filter onSixPower .nop ]

/-- Helper: filter for cards with cost `≥ 3` (Guardian threshold). -/
def cost3Filter : CardFilter := { minCost := some 3 }

/-- Helper: filter for Brute attacks (attack actions or weapon attacks). -/
def bruteAttackFilter : CardFilter := { supertypes := [.class_ .brute] }

/-- Helper: filter for Guardian attack action cards. -/
def guardianAttackAction : CardFilter :=
  { supertypes := [.class_ .guardian], types := [.action], subtypes := [.attack] }

/-- Helper: filter for Ninja attack action cards. -/
def ninjaAttackAction : CardFilter :=
  { supertypes := [.class_ .ninja], types := [.action], subtypes := [.attack] }

/-- Helper: filter for cards with `Combo`. -/
def comboFilter : CardFilter := { keywords := [.combo] }

/-- Helper: target spec for 1 weapon attack on the combat chain. -/
def targetWeaponAttack : TargetSpec := { kind := .weaponAttack }

/-- Modify the declared weapon attack and strengthen the following qualifying attack (CR 7.4.2, 7.5). -/
def weaponAttackFollowup (card : CardDef) (target next : CardFilter) (modifier : ContinuousMod)
    (power : Int) : CardDef :=
  draftCard card [] (some {
    targets := [{ kind := .weaponAttack, filter := target }]
    body := .seqL [
      .grant (.obj (.slot 0)) modifier .thisChainLink,
      .grant (.nextAttack next) (.addPower (.const power)) .thisTurn ] })

/-! ## Generic Gem (WTR000) -/

/-- Heart of Fyendal. -/
def WTR_000_B : CardDef :=
  { draftCard WTR_000_B_meta
      [ .triggered .onPitch false none none
          { body := .ifThen .lessLifeThanOpponent
              (.prim (.gainLife .controller (.const 1))) .nop } ] with status := .full }

/-! ## Brute (WTR001-WTR037) -/

/-- Shared Rhinar triggered ability: discard ≥6{p} during action phase → intimidate. -/
def rhinarAbility : List Ability :=
  [ .triggered (.onDiscard power6Filter true) false none none
      { targets := [{ kind := .hero }], body := .prim (.intimidate (.ownerOfSlot 0)) } ]

/-- Rhinar, Reckless Rampage. -/
def WTR_001 : CardDef := { draftCard WTR_001_meta rhinarAbility with status := .full }

/-- Rhinar (Young). -/
def WTR_002 : CardDef := { draftCard WTR_002_meta rhinarAbility with status := .full }

/-- Romping Club. -/
def WTR_003 : CardDef :=
  { draftCard WTR_003_meta
      [ weaponAttackAbility 2
      , .triggered (.onDiscard power6Filter false) true none none
          { body := .grant .self_ (.addPower (.const 1)) .thisTurn } ] with status := .full }

/-- Scabskin Leathers. -/
def WTR_004 : CardDef :=
  { draftCard WTR_004_meta
      [ .activated .action true { actionPoints := 1 } [] none false
          { body := .rollDie6 ⟨0⟩ .nil (.prim (.gainAP .controller (.halfRoundDown ⟨0⟩))) } ] with status := .full }

/-- Barkbone Strapping. -/
def WTR_005 : CardDef :=
  { draftCard WTR_005_meta
      [ .activated .instant false {} [{ cost := .destroySelf }] none false
          { body := .rollDie6 ⟨0⟩ .nil (.prim (.gainResource .controller (.halfRoundDown ⟨0⟩))) } ]
    with status := .full }

/-- Intimidate a hero chosen when the attack trigger is stacked (CR 7.2.3, 8.5.10b). -/
def intimidateOnAttack : Ability :=
  .triggered .onAttack false none none
    { targets := [{ kind := .hero }], body := .prim (.intimidate (.ownerOfSlot 0)) }

/-- Alpha Rampage. -/
def WTR_006_R : CardDef :=
  { draftCard WTR_006_R_meta [intimidateOnAttack]
      (some { extraCosts := [{ cost := .discardRandom 1 }] }) with status := .full }

/-- Bloodrush Bellow. -/
def WTR_007_Y : CardDef :=
  { draftCard WTR_007_Y_meta []
      (some
        { extraCosts := [{ cost := .discardRandom 1 }]
          body := .seqL
            [ .grant (.allAttacks bruteAttackFilter) (.addPower (.const 2)) .thisTurn
            , .ifThen (.lastDiscardedMatches power6Filter)
                (.seqL
                  [ .prim (.draw .controller (.const 2))
                  , .grant .self_ (.grantKeyword .goAgain) .thisTurn ])
                .nop ] }) with status := .full }

/-- Reckless Swing. -/
def WTR_008_B : CardDef :=
  { draftCard WTR_008_B_meta []
      (some
        { extraCosts := [{ cost := .discardRandom 1 }]
          body := .ifThen (.lastDiscardedMatches power6Filter)
            (.prim (.dealDamage .generic .attackingHero (.const 2)))
            .nop }) with status := .full }

/-- Sand Sketched Plan. -/
def WTR_009_B : CardDef :=
  let shuffleDeck := Effect.prim (.shuffleZone .controller .deck)
  { draftCard WTR_009_B_meta []
      (some
        { body := .seqL
            [ .prim (.searchDeck .controller .any (some 1) .hand false none false)
            , .ifThen (.zoneCountGe .controller .hand .any 2) (.prim (.shuffleZone .controller .hand)) .nop
            , .discardTopOfHand .controller power6Filter
                (.seqL [shuffleDeck, .prim (.gainAP .controller (.const 2))]) shuffleDeck ] })
    with status := .full }

/-- Bone Head Barrier. -/
def WTR_010_Y : CardDef :=
  { draftCard WTR_010_Y_meta []
      (some
        { body := .rollDie6 ⟨0⟩ .nil
            (.prim (.preventNextDamage .controller (.varVal ⟨0⟩) .thisTurn)) }) with status := .full }

/-- Shared 3-color helper for Breakneck Battery. -/
def breakneckBattery (base : CardDef) : CardDef :=
  draftCard base []
    (some
      { extraCosts := [{ cost := .discardRandom 1 }]
        body := .ifThen (.lastDiscardedMatches power6Filter)
          (.grant .self_ (.grantKeyword .goAgain) .thisChainLink)
          .nop })

/-- Breakneck Battery Red. -/
def WTR_011_R : CardDef := { breakneckBattery WTR_011_R_meta with status := .full }
/-- Breakneck Battery Yellow. -/
def WTR_012_Y : CardDef := { breakneckBattery WTR_012_Y_meta with status := .full }
/-- Breakneck Battery Blue. -/
def WTR_013_B : CardDef := { breakneckBattery WTR_013_B_meta with status := .full }

/-- Draw when attacking if the card discarded to pay for this attack had at least 6 power. -/
def savageFeast (base : CardDef) : CardDef :=
  draftCard base
    [ .triggered .onAttack false none (some (.lastDiscardedMatches power6Filter))
        { body := .prim (.draw .controller (.const 1)) } ]
    (some { extraCosts := [{ cost := .discardRandom 1 }] })

/-- Savage Feast Red. -/
def WTR_014_R : CardDef := { savageFeast WTR_014_R_meta with status := .full }

/-- Savage Feast Yellow. -/
def WTR_015_Y : CardDef := { savageFeast WTR_015_Y_meta with status := .full }

/-- Savage Feast Blue. -/
def WTR_016_B : CardDef := { savageFeast WTR_016_B_meta with status := .full }

/-- Shared 3-color helper for Barraging Beatdown (+4/+3/+2 if <2 non-equip defenders). -/
def barragingBeatdown (base : CardDef) (bonus : Int) : CardDef :=
  draftCard base []
    (some
      { targets := [{ kind := .hero }]
        body := .seqL
          [ .grant (.nextAttack bruteAttackFilter)
              (.conditionalPower (.defendedByFewerNonEquip 2) bonus)
              .thisTurn
          , .prim (.intimidate (.ownerOfSlot 0)) ] })

/-- Barraging Beatdown Red. -/
def WTR_017_R : CardDef := { barragingBeatdown WTR_017_R_meta 4 with status := .full }
/-- Barraging Beatdown Yellow. -/
def WTR_018_Y : CardDef := { barragingBeatdown WTR_018_Y_meta 3 with status := .full }
/-- Barraging Beatdown Blue. -/
def WTR_019_B : CardDef := { barragingBeatdown WTR_019_B_meta 2 with status := .full }

/-- Attack with a mandatory random discard in addition to its asset cost. -/
def randomDiscardAttack (base : CardDef) : CardDef :=
  draftCard base [] (some { extraCosts := [{ cost := .discardRandom 1 }] })

/-- Savage Swing Red. -/
def WTR_020_R : CardDef := { randomDiscardAttack WTR_020_R_meta with status := .full }

/-- Savage Swing Yellow. -/
def WTR_021_Y : CardDef := { randomDiscardAttack WTR_021_Y_meta with status := .full }

/-- Savage Swing Blue. -/
def WTR_022_B : CardDef := { randomDiscardAttack WTR_022_B_meta with status := .full }

/-- Give an attack a triggered Intimidate when it attacks. -/
def intimidateAttack (base : CardDef) : CardDef :=
  draftCard base [intimidateOnAttack]

/-- Attach the Pack Hunt attack trigger to its generated metadata. -/
abbrev packHunt := intimidateAttack

/-- Pack Hunt Red. -/
def WTR_023_R : CardDef := { packHunt WTR_023_R_meta with status := .full }
/-- Pack Hunt Yellow. -/
def WTR_024_Y : CardDef := { packHunt WTR_024_Y_meta with status := .full }
/-- Pack Hunt Blue. -/
def WTR_025_B : CardDef := { packHunt WTR_025_B_meta with status := .full }
/-- Smash Instinct Red. -/
def WTR_026_R : CardDef := { intimidateAttack WTR_026_R_meta with status := .full }
/-- Smash Instinct Yellow. -/
def WTR_027_Y : CardDef := { intimidateAttack WTR_027_Y_meta with status := .full }
/-- Smash Instinct Blue. -/
def WTR_028_B : CardDef := { intimidateAttack WTR_028_B_meta with status := .full }

/-- Wrecker Romp Red. -/
def WTR_029_R : CardDef := { randomDiscardAttack WTR_029_R_meta with status := .full }

/-- Wrecker Romp Yellow. -/
def WTR_030_Y : CardDef := { randomDiscardAttack WTR_030_Y_meta with status := .full }

/-- Wrecker Romp Blue. -/
def WTR_031_B : CardDef := { randomDiscardAttack WTR_031_B_meta with status := .full }

/-- Shared 3-color helper for Awakening Bellow (intimidate + next Brute attack +3/+2/+1). -/
def awakeningBellow (base : CardDef) (bonus : Int) : CardDef :=
  draftCard base []
    (some
      { targets := [{ kind := .hero }]
        body := .seqL
          [ .prim (.intimidate (.ownerOfSlot 0))
          , .grant (.nextCardPlayed { supertypes := [.class_ .brute], types := [.action], subtypes := [.attack] })
              (.addPower (.const bonus))
              .thisTurn ] })

/-- Awakening Bellow Red. -/
def WTR_032_R : CardDef := { awakeningBellow WTR_032_R_meta 3 with status := .full }
/-- Awakening Bellow Yellow. -/
def WTR_033_Y : CardDef := { awakeningBellow WTR_033_Y_meta 2 with status := .full }
/-- Awakening Bellow Blue. -/
def WTR_034_B : CardDef := { awakeningBellow WTR_034_B_meta 1 with status := .full }

/-- Give the next Brute attack extra power after paying a random discard. -/
def primevalBellow (base : CardDef) (bonus : Int) : CardDef :=
  draftCard base []
    (some
      { extraCosts := [{ cost := .discardRandom 1 }]
        body := .grant (.nextAttack bruteAttackFilter) (.addPower (.const bonus)) .thisTurn })

/-- Primeval Bellow Red. -/
def WTR_035_R : CardDef := { primevalBellow WTR_035_R_meta 5 with status := .full }

/-- Primeval Bellow Yellow. -/
def WTR_036_Y : CardDef := { primevalBellow WTR_036_Y_meta 4 with status := .full }

/-- Primeval Bellow Blue. -/
def WTR_037_B : CardDef := { primevalBellow WTR_037_B_meta 3 with status := .full }

/-! ## Guardian (WTR038-WTR075) -/

/-- Shared Bravo activated ability: Action {r}{r}: cost ≥3 attack actions get dominate. Go again. -/
def bravoAbility : List Ability :=
  [ .activated .action false { actionPoints := 1, resources := 2 } [] none true
      { body := .grant
          (.allMatching .controller { types := [.action], subtypes := [.attack], minCost := some 3 })
          (.grantKeyword .dominate)
          .thisTurn } ]

/-- Bravo, Showstopper. -/
def WTR_038 : CardDef := { draftCard WTR_038_meta bravoAbility with status := .full }

/-- Bravo (Young). -/
def WTR_039 : CardDef := { draftCard WTR_039_meta bravoAbility with status := .full }

/-- Anothos. -/
def WTR_040 : CardDef :=
  { draftCard WTR_040_meta
      [ weaponAttackAbility 3
      , .static_ (some (.zoneCountGe .controller .pitch cost3Filter 2)) .self_ (.addPower (.const 2)) ]
    with status := .full }

/-- Tectonic Plating. -/
def WTR_041 : CardDef :=
  { draftCard WTR_041_meta
      [ .activated .action true { actionPoints := 1, resources := 1 } [] none true
          { body := .prim (.createToken .controller ⟨"WTR_075"⟩ 1) } ] with status := .full }

/-- Helm of Isen's Peak. -/
def WTR_042 : CardDef :=
  { draftCard WTR_042_meta
      [ .activated .action false { actionPoints := 1, resources := 1 } [{ cost := .destroySelf }] none false
          { body := .grant (.hero .controller) (.addIntellect 1) .thisTurn } ] with status := .full }

/-- Crippling Crush. -/
def WTR_043_R : CardDef :=
  { draftCard WTR_043_R_meta
      [ .triggered .onCrush false none none
          { body := .prim (.discardRandom .defendingHero (.const 2)) } ] with status := .full }

/-- Spinal Crush. -/
def WTR_044_R : CardDef :=
  { draftCard WTR_044_R_meta
      [ .triggered .onCrush false none none
          { body := .grant (.playerActionsAndAttacks .defendingHero) .cantGainGoAgain .nextActionPhase } ]
    with status := .full }

/-- Cranial Crush. -/
def WTR_045_B : CardDef :=
  { draftCard WTR_045_B_meta
      [ .triggered .onCrush false none none
          { body := .grant (.hero .defendingHero) .cantDrawCards .nextActionPhase } ]
    with status := .full }

/-- Forged for War. -/
def WTR_046_Y : CardDef :=
  { draftCard WTR_046_Y_meta
      [ .static_ none (.allMatching .controller { types := [.equipment] }) (.addDefense (.const 1))
      , .triggered .onStartOfActionPhase false none none { body := .prim (.destroy .self_) } ]
    with status := .full }

/-- Show Time! -/
def WTR_047_B : CardDef :=
  { draftCard WTR_047_B_meta
      [ .triggered .onEnterArena false none none
          { body := .prim (.searchDeck .controller guardianAttackAction (some 1) .hand true none) }
      , .triggered .onStartOfActionPhase false none none
          { body := .seqL [.prim (.destroy .self_), .prim (.draw .controller (.const 1))] } ]
    with status := .full }

/-- Shared 3-color helper for Disable (Crush → defending hero's arsenal to deck bottom). -/
def disableCard (base : CardDef) : CardDef :=
  draftCard base
    [ .triggered .onCrush false none none
        { body := .prim (.putArsenalOnDeckBottom .defendingHero) } ]

/-- Disable Red. -/
def WTR_048_R : CardDef := { disableCard WTR_048_R_meta with status := .full }
/-- Disable Yellow. -/
def WTR_049_Y : CardDef := { disableCard WTR_049_Y_meta with status := .full }
/-- Disable Blue. -/
def WTR_050_B : CardDef := { disableCard WTR_050_B_meta with status := .full }

/-- Shared 3-color helper for Staunch Response (optional pay 4 → +3{d}). -/
def staunchResponse (base : CardDef) : CardDef :=
  draftCard base []
    (some
      { extraCosts := [{ cost := .payResources 4, optional := true }]
        body := .ifThen .additionalCostPaid
          (.grant .self_ (.addDefense (.const 3)) .thisChainLink)
          .nop })

/-- Staunch Response Red. -/
def WTR_051_R : CardDef := { staunchResponse WTR_051_R_meta with status := .full }
/-- Staunch Response Yellow. -/
def WTR_052_Y : CardDef := { staunchResponse WTR_052_Y_meta with status := .full }
/-- Staunch Response Blue. -/
def WTR_053_B : CardDef := { staunchResponse WTR_053_B_meta with status := .full }

/-- Shared 3-color helper for Blessing of Deliverance (reveal top 3/2/1, gain life for cost ≥3). -/
def blessingOfDeliverance (base : CardDef) (revealCount : Nat) : CardDef :=
  draftCard base
    [ .triggered .onEnterArena false none none
        { body := .ifThen (.zoneCountGe .controller .pitch cost3Filter 1)
            (.prim (.draw .controller (.const 1))) .nop }
    , .triggered .onStartOfActionPhase false none none
        { body := .seqL
            [ .prim (.destroy .self_)
            , .bindRevealTopCount .controller revealCount cost3Filter ⟨0⟩
                (.prim (.gainLife .controller (.varVal ⟨0⟩))) ] } ]

/-- Blessing of Deliverance Red. -/
def WTR_054_R : CardDef := { blessingOfDeliverance WTR_054_R_meta 3 with status := .full }
/-- Blessing of Deliverance Yellow. -/
def WTR_055_Y : CardDef := { blessingOfDeliverance WTR_055_Y_meta 2 with status := .full }
/-- Blessing of Deliverance Blue. -/
def WTR_056_B : CardDef := { blessingOfDeliverance WTR_056_B_meta 1 with status := .full }

/-- Shared 3-color helper for Buckling Blow (Crush → `-1{d}` counter on target equipment). -/
def bucklingBlow (base : CardDef) : CardDef :=
  draftCard base
    [ .triggered .onCrush false none none
        { targets := [{ kind := .equipment .defendingHero }]
          body := .prim (.addCounter (.slot 0) .minusOneDefense (.const 1)) } ]

/-- Buckling Blow Red. -/
def WTR_057_R : CardDef := { bucklingBlow WTR_057_R_meta with status := .full }
/-- Buckling Blow Yellow. -/
def WTR_058_Y : CardDef := { bucklingBlow WTR_058_Y_meta with status := .full }
/-- Buckling Blow Blue. -/
def WTR_059_B : CardDef := { bucklingBlow WTR_059_B_meta with status := .full }

/-- Increase the cost of the damaged player's first action on their next turn. -/
def cartilageCrush (base : CardDef) : CardDef :=
  draftCard base
    [ .triggered .onCrush false none none
        { body := .grant (.firstActionNextTurn .defendingHero) (.modifyCost 1) .untilEndOfNextTurn } ]

/-- Cartilage Crush Red. -/
def WTR_060_R : CardDef := { cartilageCrush WTR_060_R_meta with status := .full }

/-- Cartilage Crush Yellow. -/
def WTR_061_Y : CardDef := { cartilageCrush WTR_061_Y_meta with status := .full }

/-- Cartilage Crush Blue. -/
def WTR_062_B : CardDef := { cartilageCrush WTR_062_B_meta with status := .full }

/-- Turn off the damaged hero's abilities through their next turn. -/
def crushConfidence (base : CardDef) : CardDef :=
  draftCard base
    [ .triggered .onCrush false none none
        { body := .grant (.hero .defendingHero) .loseAllAbilities .untilEndOfNextTurn } ]

/-- Crush Confidence Red. -/
def WTR_063_R : CardDef := { crushConfidence WTR_063_R_meta with status := .full }

/-- Crush Confidence Yellow. -/
def WTR_064_Y : CardDef := { crushConfidence WTR_064_Y_meta with status := .full }

/-- Crush Confidence Blue. -/
def WTR_065_B : CardDef := { crushConfidence WTR_065_B_meta with status := .full }

/-- Reduce the first attack on the damaged player's next turn. -/
def debilitate (base : CardDef) : CardDef :=
  draftCard base
    [ .triggered .onCrush false none none
        { body := .grant (.firstAttackNextTurn .defendingHero) (.addPower (.const (-2))) .untilEndOfNextTurn } ]

/-- Debilitate Red. -/
def WTR_066_R : CardDef := { debilitate WTR_066_R_meta with status := .full }

/-- Debilitate Yellow. -/
def WTR_067_Y : CardDef := { debilitate WTR_067_Y_meta with status := .full }

/-- Debilitate Blue. -/
def WTR_068_B : CardDef := { debilitate WTR_068_B_meta with status := .full }

/-- Emerging Power turns into a bonus for the next Guardian attack action this turn. -/
def emergingPower (base : CardDef) (bonus : Int) : CardDef :=
  draftCard base
    [ .triggered .onStartOfActionPhase false none none
        { body := .seqL
            [ .prim (.destroy .self_)
            , .grant (.nextCardPlayed { CardFilter.attackAction with supertypes := [.class_ .guardian] })
                (.addPower (.const bonus)) .thisTurn ] } ]

/-- Emerging Power Red. -/
def WTR_069_R : CardDef := { emergingPower WTR_069_R_meta 3 with status := .full }

/-- Emerging Power Yellow. -/
def WTR_070_Y : CardDef := { emergingPower WTR_070_Y_meta 2 with status := .full }

/-- Emerging Power Blue. -/
def WTR_071_B : CardDef := { emergingPower WTR_071_B_meta 1 with status := .full }


/-- Give defending cards at the printed cost threshold a defense bonus. -/
def stonewallConfidence (base : CardDef) (bonus : Int) : CardDef :=
  draftCard base
    [ .static_ none (.allMatching .controller { minCost := some 3 }) (.addDefenseWhileDefending bonus)
    , .triggered .onStartOfActionPhase false none none { body := .prim (.destroy .self_) } ]

/-- Stonewall Confidence Red. -/
def WTR_072_R : CardDef := { stonewallConfidence WTR_072_R_meta 4 with status := .full }

/-- Stonewall Confidence Yellow. -/
def WTR_073_Y : CardDef := { stonewallConfidence WTR_073_Y_meta 3 with status := .full }

/-- Stonewall Confidence Blue. -/
def WTR_074_B : CardDef := { stonewallConfidence WTR_074_B_meta 2 with status := .full }

/-- Attach an ability that triggers when the card defends with the specified companions. -/
def defendTogether (base : CardDef) (requirements : List DefendingCompanion) (body : Effect) : CardDef :=
  draftCard base [.triggered (.onDefendTogether requirements) false none none { body }]

/-- Equipment with Unity gains one defense through the end of the turn. -/
def unityArmor (base : CardDef) : CardDef :=
  defendTogether base [{ fromHand := true }] (.grant .self_ (.addDefense (.const 1)) .thisTurn)

/-- Seismic Surge reduces the cost of the next Guardian attack action. -/
def WTR_075 : CardDef :=
  { draftCard WTR_075_meta
      [ .triggered .onStartOfActionPhase false none none
          { body := .seqL
              [ .prim (.destroy .self_)
              , .grant (.nextCardPlayed guardianAttackAction) (.modifyCost (-1)) .thisTurn ] } ]
    with status := .full }

/-! ## Ninja (WTR076-WTR112) -/

/-- Shared Katsu hero ability: first attack action hit each turn → may discard cost 0 to tutor Combo. -/
def katsuAbility : List Ability :=
  let zeroCost : CardFilter := { maxCost := some 0 }
  [ .triggered .onAttackActionHit false (some 1) none
      { body := .ifThen (.zoneCountGe .controller .hand zeroCost 1)
          (.may
            (.prim (.discardChoice .controller zeroCost (.const 1)))
            (.prim (.searchDeck .controller comboFilter (some 1) .banished true (some .thisTurn))))
          .nop } ]

/-- Katsu, the Wanderer. -/
def WTR_076 : CardDef := { draftCard WTR_076_meta katsuAbility with status := .full }

/-- Katsu (Young). -/
def WTR_077 : CardDef := { draftCard WTR_077_meta katsuAbility with status := .full }

/-- Harmonized Kodachi. -/
def WTR_078 : CardDef :=
  { draftCard WTR_078_meta
      [ weaponAttackAbility 1
      , .static_ (some (.zoneCountGe .controller .pitch { maxCost := some 0 } 1)) .self_
          (.grantKeyword .goAgain) ]
    with status := .full }

/-- Mask of Momentum. -/
def WTR_079 : CardDef :=
  { draftCard WTR_079_meta
      [ .triggered (.onConsecutiveHitLink 3) true none none
          { body := .prim (.draw .controller (.const 1)) } ] with status := .full }

/-- Breaking Scales. -/
def WTR_080 : CardDef :=
  { draftCard WTR_080_meta
      [ .activated .attackReaction false {} [{ cost := .destroySelf }] none false
          { targets := [{ kind := .attackAction, filter := comboFilter }]
            body := .grant (.obj (.slot 0)) (.addPower (.const 1)) .thisTurn } ] with status := .full }

/-- Lord of Wind. -/
def WTR_081_B : CardDef :=
  { draftCard WTR_081_B_meta []
      (some
        { extraCosts := [{ cost := .payX, optional := true, cond := some (.prevChainLinkNamed "Mugenshi: RELEASE") }]
          onPayX := some
            ( { nameIn := ["Surging Strike", "Whelming Gustwave", "Mugenshi: RELEASE"] }
            , .grant (.obj .currentAttack) (.addPower .xValue) .thisChainLink ) }) with status := .full }

/-- Ancestral Empowerment. -/
def WTR_082_R : CardDef :=
  { draftCard WTR_082_R_meta []
      (some
        { targets := [{ kind := .attackAction, filter := ninjaAttackAction }]
          body := .seqL
            [ .grant (.obj (.slot 0)) (.addPower (.const 1)) .thisChainLink
            , .prim (.draw .controller (.const 1)) ] }) with status := .full }

/-- Mugenshi: RELEASE. -/
def WTR_083_Y : CardDef :=
  { draftCard WTR_083_Y_meta []
      (some
        { body := .ifThen (.prevChainLinkNamed "Whelming Gustwave")
            (.seqL
              [ .grant .self_ (.addPower (.const 1)) .thisChainLink
              , .grant .self_ (.grantKeyword .goAgain) .thisChainLink
              , .grant .self_
                  (.grantTrigger .onHit none
                    (.prim (.searchDeck .controller { nameIn := ["Lord of Wind"] } none .hand true none)))
                  .thisChainLink ])
            .nop }) with status := .full }

/-- Hurricane Technique. -/
def WTR_084_Y : CardDef :=
  { draftCard WTR_084_Y_meta []
      (some
        { body := .ifThen (.prevChainLinkNamed "Rising Knee Thrust")
            (.seqL
              [ .grant .self_ (.addPower (.const 1)) .thisChainLink
              , .grant .self_ (.grantKeyword .goAgain) .thisChainLink
              , .grant .self_
                  (.grantTrigger .onHit none (.prim (.moveCard .self_ .hand .top false)))
                  .thisChainLink ])
            .nop }) with status := .full }

/-- Pounding Gale. -/
def WTR_085_R : CardDef :=
  { draftCard WTR_085_R_meta []
      (some
        { body := .ifThen (.prevChainLinkNamed "Open the Center")
            (.grant .self_ .doubleDamageToHero .thisChainLink)
            .nop }) with status := .full }

/-- Shared 3-color helper for Fluster Fist (Combo: +1{p} per hit this combat chain). -/
def flusterFist (base : CardDef) : CardDef :=
  draftCard base []
    (some
      { body := .ifThen (.prevChainLinkNamed "Open the Center")
          (.grant .self_ (.addPower .chainHits) .thisChainLink)
          .nop })

/-- Fluster Fist Red. -/
def WTR_086_R : CardDef := { flusterFist WTR_086_R_meta with status := .full }
/-- Fluster Fist Yellow. -/
def WTR_087_Y : CardDef := { flusterFist WTR_087_Y_meta with status := .full }
/-- Fluster Fist Blue. -/
def WTR_088_B : CardDef := { flusterFist WTR_088_B_meta with status := .full }

/-- Run an attack's combo effect when the preceding link has the required attack name. -/
def comboAttack (base : CardDef) (preceding : String) (effect : Effect) : CardDef :=
  draftCard base [] (some { body := .ifThen (.prevChainLinkNamed preceding) effect .nop })

/-- Shared Combo effect for Blackout Kick. -/
def blackoutKick (base : CardDef) : CardDef :=
  comboAttack base "Rising Knee Thrust" (.grant .self_ (.addPower (.const 3)) .thisChainLink)

/-- Blackout Kick Red. -/
def WTR_089_R : CardDef := { blackoutKick WTR_089_R_meta with status := .full }

/-- Blackout Kick Yellow. -/
def WTR_090_Y : CardDef := { blackoutKick WTR_090_Y_meta with status := .full }

/-- Blackout Kick Blue. -/
def WTR_091_B : CardDef := { blackoutKick WTR_091_B_meta with status := .full }

/-- Flic Flak can strengthen the next card its controller defends with. -/
def flicFlak (base : CardDef) : CardDef :=
  draftCard base [] (some { body := .grant (.nextDefend comboFilter) (.addDefense (.const 2)) .thisTurn })

/-- Flic Flak Red. -/
def WTR_092_R : CardDef := { flicFlak WTR_092_R_meta with status := .full }

/-- Flic Flak Yellow. -/
def WTR_093_Y : CardDef := { flicFlak WTR_093_Y_meta with status := .full }

/-- Flic Flak Blue. -/
def WTR_094_B : CardDef := { flicFlak WTR_094_B_meta with status := .full }

/-- Shared Combo effect for Open the Center. -/
def openTheCenter (base : CardDef) : CardDef :=
  comboAttack base "Head Jab" (.seqL
    [ .grant .self_ (.addPower (.const 1)) .thisChainLink
    , .grant .self_ (.grantKeyword .goAgain) .thisChainLink
    , .grant .self_ (.grantKeyword .dominate) .thisChainLink ])

/-- Open the Center Red. -/
def WTR_095_R : CardDef := { openTheCenter WTR_095_R_meta with status := .full }

/-- Open the Center Yellow. -/
def WTR_096_Y : CardDef := { openTheCenter WTR_096_Y_meta with status := .full }

/-- Open the Center Blue. -/
def WTR_097_B : CardDef := { openTheCenter WTR_097_B_meta with status := .full }

/-- Head Jab Red, whose printed Go Again is handled by combat resolution. -/
def WTR_098_R : CardDef := { WTR_098_R_meta with status := .full }
/-- Head Jab Yellow, whose printed Go Again is handled by combat resolution. -/
def WTR_099_Y : CardDef := { WTR_099_Y_meta with status := .full }
/-- Head Jab Blue, whose printed Go Again is handled by combat resolution. -/
def WTR_100_B : CardDef := { WTR_100_B_meta with status := .full }

/-- Leg Tap Red, whose printed Go Again is handled by combat resolution. -/
def WTR_101_R : CardDef := { WTR_101_R_meta with status := .full }

/-- Leg Tap Yellow, whose printed Go Again is handled by combat resolution. -/
def WTR_102_Y : CardDef := { WTR_102_Y_meta with status := .full }

/-- Leg Tap Blue, whose printed Go Again is handled by combat resolution. -/
def WTR_103_B : CardDef := { WTR_103_B_meta with status := .full }

/-- Shared Combo effect for Rising Knee Thrust. -/
def risingKneeThrust (base : CardDef) : CardDef :=
  comboAttack base "Leg Tap" (.seqL
    [ .grant .self_ (.addPower (.const 2)) .thisChainLink
    , .grant .self_ (.grantKeyword .goAgain) .thisChainLink ])

/-- Rising Knee Thrust Red. -/
def WTR_104_R : CardDef := { risingKneeThrust WTR_104_R_meta with status := .full }

/-- Rising Knee Thrust Yellow. -/
def WTR_105_Y : CardDef := { risingKneeThrust WTR_105_Y_meta with status := .full }

/-- Rising Knee Thrust Blue. -/
def WTR_106_B : CardDef := { risingKneeThrust WTR_106_B_meta with status := .full }

/-- Surging Strike Red, whose printed Go Again is handled by combat resolution. -/
def WTR_107_R : CardDef := { WTR_107_R_meta with status := .full }
/-- Surging Strike Yellow, whose printed Go Again is handled by combat resolution. -/
def WTR_108_Y : CardDef := { WTR_108_Y_meta with status := .full }
/-- Surging Strike Blue, whose printed Go Again is handled by combat resolution. -/
def WTR_109_B : CardDef := { WTR_109_B_meta with status := .full }

/-- Shared 3-color helper for Whelming Gustwave (Combo: +1{p}, go again, onHit draw 1). -/
def whelmingGustwave (base : CardDef) : CardDef :=
  draftCard base []
    (some
      { body := .ifThen (.prevChainLinkNamed "Surging Strike")
          (.seqL
            [ .grant .self_ (.addPower (.const 1)) .thisChainLink
            , .grant .self_ (.grantKeyword .goAgain) .thisChainLink
            , .grant .self_
                (.grantTrigger .onHit none (.prim (.draw .controller (.const 1))))
                .thisChainLink ])
          .nop })

/-- Whelming Gustwave Red. -/
def WTR_110_R : CardDef := { whelmingGustwave WTR_110_R_meta with status := .full }
/-- Whelming Gustwave Yellow. -/
def WTR_111_Y : CardDef := { whelmingGustwave WTR_111_Y_meta with status := .full }
/-- Whelming Gustwave Blue. -/
def WTR_112_B : CardDef := { whelmingGustwave WTR_112_B_meta with status := .full }

/-! ## Warrior (WTR113-WTR149) -/

/-- Shared Dorinthea hero ability: first weapon attack hit each turn → additional weapon attack. -/
def dorintheaAbility : List Ability :=
  [ .triggered .onWeaponAttackHit true none none
      { body := .may (.grant (.obj .currentAttack) .additionalWeaponAttack .thisTurn) .nop } ]

/-- Dorinthea Ironsong. -/
def WTR_113 : CardDef := { draftCard WTR_113_meta dorintheaAbility with status := .full }

/-- Dorinthea (Young). -/
def WTR_114 : CardDef := { draftCard WTR_114_meta dorintheaAbility with status := .full }

/-- Dawnblade. -/
def WTR_115 : CardDef :=
  { draftCard WTR_115_meta
      [ weaponAttackAbility 1
      , .triggered .onHit false (some 2) none
          { body := .prim (.addCounter .self_ .plusOnePower (.const 1)) }
      , .triggered .onStartOfEndPhase false none none
          { body := .ifThen .sourceNotHitThisTurn (.prim (.removeAllCounters .self_ (some .plusOnePower))) .nop } ]
    with status := .full }

/-- Braveforge Bracers. -/
def WTR_116 : CardDef :=
  { draftCard WTR_116_meta
      [ .activated .action true { actionPoints := 1, resources := 1 } [] (some .weaponHitThisTurn) true
          { body := .grant (.nextAttack CardFilter.weaponAttack) (.addPower (.const 1)) .thisTurn } ]
    with status := .full }

/-- Refraction Bolters. -/
def WTR_117 : CardDef :=
  { draftCard WTR_117_meta
      [ .triggered .onWeaponAttackHit false none none
          { body := .ifThen .sourceInArena
              (.may (.prim (.destroy .self_))
                (.ifThen (.not_ .sourceInArena)
                  (.grant (.obj .currentAttack) (.grantKeyword .goAgain) .thisChainLink) .nop))
              .nop } ] with status := .full }

/-- Glint the Quicksilver. -/
def WTR_118_B : CardDef :=
  { draftCard WTR_118_B_meta []
      (some
        { targets := [targetWeaponAttack]
          body := .seqL
            [ .grant (.obj (.slot 0)) (.grantKeyword .goAgain) .thisChainLink
            , .ifThen .defendedFromHandThisLink (.prim (.draw .controller (.const 1))) .nop ] }) with status := .full }

/-- Steelblade Supremacy. -/
def WTR_119_R : CardDef :=
  { draftCard WTR_119_R_meta []
    (some
      { targets := [{ kind := .weapon .controller }]
        body := .seqL
          [ .grant (.obj (.slot 0)) (.addPower (.const 2)) .thisTurn
          , .grant (.obj (.slot 0))
              (.grantTrigger .onHit none (.prim (.draw .controller (.const 1))))
              .thisTurn ] }) with status := .full }

/-- Rout. -/
def WTR_120_R : CardDef :=
  { draftCard WTR_120_R_meta []
      (some
        { targets := [targetWeaponAttack]
          body := .seqL
            [ .grant (.obj (.slot 0)) (.addPower (.const 3)) .thisChainLink
            , .ifThen .defendedFromHandThisLink
                (.prim (.returnDefendingCardToHand CardFilter.nonEquipment))
                .nop ] }) with status := .full }

/-- Singing Steelblade. -/
def WTR_121_Y : CardDef :=
  { draftCard WTR_121_Y_meta []
      (some
        { targets := [targetWeaponAttack]
          body := .seqL
            [ .grant (.obj (.slot 0)) (.addPower (.const 1)) .thisChainLink
            , .ifThen .defendedFromHandThisLink
                (.prim (.searchDeck .controller { types := [.attackReaction] } (some 1)
                  .banished true (some .thisChainLink))) .nop ] }) with status := .full }

/-- Ironsong Determination. -/
def WTR_122_Y : CardDef :=
  { draftCard WTR_122_Y_meta []
      (some
        { targets := [{ kind := .anyWeapon }]
          body := .seqL
            [ .grant .targetedWeaponAttacks (.addPower (.const 1)) .thisTurn
            , .grant .targetedWeaponAttacks (.grantKeyword .dominate) .thisTurn ] }) with status := .full }

/-- Shared 3-color helper for Overpower (weapon attack +base, or +repriseBonus if Reprise). -/
def overpowerCard (base : CardDef) (baseBonus repriseBonus : Int) : CardDef :=
  draftCard base []
    (some
      { targets := [targetWeaponAttack]
        body := .ifThen .defendedFromHandThisLink
          (.grant (.obj (.slot 0)) (.addPower (.const repriseBonus)) .thisChainLink)
          (.grant (.obj (.slot 0)) (.addPower (.const baseBonus)) .thisChainLink) })

/-- Overpower Red. -/
def WTR_123_R : CardDef := { overpowerCard WTR_123_R_meta 4 6 with status := .full }
/-- Overpower Yellow. -/
def WTR_124_Y : CardDef := { overpowerCard WTR_124_Y_meta 3 5 with status := .full }
/-- Overpower Blue. -/
def WTR_125_B : CardDef := { overpowerCard WTR_125_B_meta 2 4 with status := .full }

/-- Deal generic damage on resolution if the reaction defends a weapon attack. -/
def steelbladeShunt (base : CardDef) : CardDef :=
  draftCard base []
    (some
      { body := .ifThen .defendingWeaponAttack
          (.prim (.dealDamage .generic .attackingHero (.const 1))) .nop })

/-- Steelblade Shunt Red. -/
def WTR_126_R : CardDef := { steelbladeShunt WTR_126_R_meta with status := .full }

/-- Steelblade Shunt Yellow. -/
def WTR_127_Y : CardDef := { steelbladeShunt WTR_127_Y_meta with status := .full }

/-- Steelblade Shunt Blue. -/
def WTR_128_B : CardDef := { steelbladeShunt WTR_128_B_meta with status := .full }

/-- Give the next weapon attack extra power and an on-hit ability granting Go Again. -/
def warriorsValor (base : CardDef) (bonus : Int) : CardDef :=
  let target := ModScope.nextAttack CardFilter.weaponAttack
  draftCard base []
    (some
      { body := .seqL
          [ .grant target (.addPower (.const bonus)) .thisTurn
          , .grant target (.grantTrigger .onHit none
              (.grant .self_ (.grantKeyword .goAgain) .thisChainLink)) .thisTurn ] })

/-- Warrior's Valor Red. -/
def WTR_129_R : CardDef := { warriorsValor WTR_129_R_meta 3 with status := .full }

/-- Warrior's Valor Yellow. -/
def WTR_130_Y : CardDef := { warriorsValor WTR_130_Y_meta 2 with status := .full }

/-- Warrior's Valor Blue. -/
def WTR_131_B : CardDef := { warriorsValor WTR_131_B_meta 1 with status := .full }

/-- Give the targeted weapon attack more power if it was defended from hand. -/
def ironsongResponse (base : CardDef) (bonus : Int) : CardDef :=
  draftCard base []
    (some
      { targets := [targetWeaponAttack]
        body := .ifThen .defendedFromHandThisLink
          (.grant (.obj (.slot 0)) (.addPower (.const bonus)) .thisChainLink) .nop })

/-- Ironsong Response Red. -/
def WTR_132_R : CardDef := { ironsongResponse WTR_132_R_meta 3 with status := .full }

/-- Ironsong Response Yellow. -/
def WTR_133_Y : CardDef := { ironsongResponse WTR_133_Y_meta 2 with status := .full }

/-- Ironsong Response Blue. -/
def WTR_134_B : CardDef := { ironsongResponse WTR_134_B_meta 1 with status := .full }

/-- Boost the current weapon attack and the controller's arena weapons on Reprise. -/
def bitingBlade (base : CardDef) (bonus : Int) : CardDef :=
  draftCard base []
    (some
      { targets := [targetWeaponAttack]
        body := .seqL
          [ .grant (.obj (.slot 0)) (.addPower (.const bonus)) .thisChainLink
          , .ifThen .defendedFromHandThisLink
              (.grant (.arenaObjectsOfType .controller .weapon) (.addPower (.const 1)) .thisTurn)
              .nop ] })

/-- Biting Blade Red. -/
def WTR_135_R : CardDef := { bitingBlade WTR_135_R_meta 3 with status := .full }

/-- Biting Blade Yellow. -/
def WTR_136_Y : CardDef := { bitingBlade WTR_136_Y_meta 2 with status := .full }

/-- Biting Blade Blue. -/
def WTR_137_B : CardDef := { bitingBlade WTR_137_B_meta 1 with status := .full }

/-- Reprise draws before its controller chooses a card and a deck position. -/
def strokeOfForesight (base : CardDef) (bonus : Int) : CardDef :=
  let handToDeck := Effect.chooseOne (EffectList.ofList
    [ .prim (.putHandOnDeck .controller .top)
    , .prim (.putHandOnDeck .controller .bottom) ])
  draftCard base []
    (some
      { targets := [targetWeaponAttack]
        body := .seqL
          [ .grant (.obj (.slot 0)) (.addPower (.const bonus)) .thisChainLink
          , .ifThen .defendedFromHandThisLink
              (.seqL
                [ .prim (.draw .controller (.const 1))
                , .ifThen (.zoneEmpty .controller .hand) .nop handToDeck ])
              .nop ] })

/-- Stroke of Foresight Red. -/
def WTR_138_R : CardDef := { strokeOfForesight WTR_138_R_meta 3 with status := .full }

/-- Stroke of Foresight Yellow. -/
def WTR_139_Y : CardDef := { strokeOfForesight WTR_139_Y_meta 2 with status := .full }

/-- Stroke of Foresight Blue. -/
def WTR_140_B : CardDef := { strokeOfForesight WTR_140_B_meta 1 with status := .full }

/-- Shared 3-color helper for Sharpen Steel (next weapon attack +3/+2/+1). -/
def sharpenSteel (base : CardDef) (bonus : Int) : CardDef :=
  draftCard base []
    (some
      { body := .grant (.nextAttack CardFilter.weaponAttack) (.addPower (.const bonus)) .thisTurn })

/-- Sharpen Steel Red. -/
def WTR_141_R : CardDef := { sharpenSteel WTR_141_R_meta 3 with status := .full }
/-- Sharpen Steel Yellow. -/
def WTR_142_Y : CardDef := { sharpenSteel WTR_142_Y_meta 2 with status := .full }
/-- Sharpen Steel Blue. -/
def WTR_143_B : CardDef := { sharpenSteel WTR_143_B_meta 1 with status := .full }

/-- Give the next weapon attack extra power and Go Again. -/
def drivingBlade (base : CardDef) (bonus : Int) : CardDef :=
  let target := ModScope.nextAttack CardFilter.weaponAttack
  draftCard base []
    (some
      { body := .seqL
          [ .grant target (.addPower (.const bonus)) .thisTurn
          , .grant target (.grantKeyword .goAgain) .thisTurn ] })

/-- Driving Blade Red. -/
def WTR_144_R : CardDef := { drivingBlade WTR_144_R_meta 3 with status := .full }

/-- Driving Blade Yellow. -/
def WTR_145_Y : CardDef := { drivingBlade WTR_145_Y_meta 2 with status := .full }

/-- Driving Blade Blue. -/
def WTR_146_B : CardDef := { drivingBlade WTR_146_B_meta 1 with status := .full }

/-- Give the next weapon attack a bonus and an arsenal-dependent hit trigger. -/
def naturesPathPilgrimage (base : CardDef) (bonus : Int) : CardDef :=
  let scope := ModScope.nextAttack CardFilter.weaponAttack
  draftCard base []
    (some
      { body := .seqL
          [ .grant scope (.addPower (.const bonus)) .thisTurn
          , .grant scope
              (.grantTrigger .onHit (some (.zoneEmpty .controller .arsenal))
                (.prim (.revealTopToArsenalIf .controller { types := [.action] })))
              .thisTurn ] })

/-- Nature's Path Pilgrimage Red. -/
def WTR_147_R : CardDef := { naturesPathPilgrimage WTR_147_R_meta 3 with status := .full }

/-- Nature's Path Pilgrimage Yellow. -/
def WTR_148_Y : CardDef := { naturesPathPilgrimage WTR_148_Y_meta 2 with status := .full }

/-- Nature's Path Pilgrimage Blue. -/
def WTR_149_B : CardDef := { naturesPathPilgrimage WTR_149_B_meta 1 with status := .full }

/-! ## Generic Equipment, Attacks, Reactions, Instants, Items, Tokens (WTR150-WTR225) -/

/-- Fyendal's Spring Tunic. -/
def WTR_150 : CardDef :=
  { draftCard WTR_150_meta
      [ .triggered .onStartOfTurn false none (some (.sourceCounterLt .energy 3))
          { body := .may (.prim (.addCounter .self_ .energy (.const 1))) .nop }
      , .activated .instant false {} [{ cost := .removeCounters .energy 3 }] none false
          { body := .prim (.gainResource .controller (.const 1)) } ]
    with status := .full }

/-- Hope Merchant's Hood. -/
def WTR_151 : CardDef :=
  { draftCard WTR_151_meta
      [ .activated .instant false {} [{ cost := .destroySelf }] none false
          { body := .prim (.shuffleZoneIntoDeck .controller .hand CardFilter.any none true) } ] with status := .full }

/-- Heartened Cross Strap. -/
def WTR_152 : CardDef :=
  { draftCard WTR_152_meta
      [ .activated .action false { actionPoints := 1 } [{ cost := .destroySelf }] none true
          { body := .grant (.nextCardPlayed CardFilter.any) (.modifyCost (-2)) .thisTurn } ]
    with status := .full }

/-- Goliath Gauntlet. -/
def WTR_153 : CardDef :=
  { draftCard WTR_153_meta
      [ .activated .action false { actionPoints := 1 } [{ cost := .destroySelf }] none true
          { body := .grant (.nextCardPlayed { minCost := some 2 }) (.addPower (.const 2)) .thisTurn } ]
    with status := .full }

/-- Snapdragon Scalers. -/
def WTR_154 : CardDef :=
  { draftCard WTR_154_meta
      [ .activated .attackReaction false {} [{ cost := .destroySelf }] none false
          { targets := [{ kind := .attackAction, filter := { maxCost := some 1 } }]
            body := .grant (.obj (.slot 0)) (.grantKeyword .goAgain) .thisTurn } ] with status := .full }

/-- Ironrot Helm, with Blade Break applied when the combat chain closes. -/
def WTR_155 : CardDef := { WTR_155_meta with status := .full }
/-- Ironrot Plate, with Blade Break applied when the combat chain closes. -/
def WTR_156 : CardDef := { WTR_156_meta with status := .full }
/-- Ironrot Gauntlet, with Blade Break applied when the combat chain closes. -/
def WTR_157 : CardDef := { WTR_157_meta with status := .full }
/-- Ironrot Legs, with Blade Break applied when the combat chain closes. -/
def WTR_158 : CardDef := { WTR_158_meta with status := .full }

/-- Enlightened Strike. -/
def WTR_159_R : CardDef :=
  { draftCard WTR_159_R_meta []
      (some
        { extraCosts := [{ cost := .putHandCardOnDeckBottom }]
          modes :=
            [ { onAttack := some (.prim (.draw .controller (.const 1))) }
            , { body := .grant .self_ (.addPower (.const 2)) .thisChainLink }
            , { body := .grant .self_ (.grantKeyword .goAgain) .thisChainLink } ] }) with status := .full }

/-- Tome of Fyendal. -/
def WTR_160_Y : CardDef :=
  { draftCard WTR_160_Y_meta []
    (some
      { body := .seqL
          [ .prim (.draw .controller (.const 2))
          , .ifThen .playedFromArsenal
              (.prim (.gainLife .controller (.handCount .controller)))
              .nop ] }) with status := .full }

/-- Last Ditch Effort. -/
def WTR_161_B : CardDef :=
  { draftCard WTR_161_B_meta
      [ .triggered .onPlay false none (some (.zoneEmpty .controller .deck))
          { body := .seqL
              [ .grant .self_ (.addPower (.const 4)) .thisChainLink
              , .grant .self_ (.grantKeyword .goAgain) .thisChainLink ] } ] with status := .full }

/-- Crazy Brew. -/
def WTR_162_B : CardDef :=
  { draftCard WTR_162_B_meta
    [ .activated .action false { actionPoints := 1 } [{ cost := .destroySelf }] none false
        { body := .rollDie6 ⟨0⟩
            (.cons 1 2 (.seqL [.prim (.loseLife .controller (.const 2)), .prim (.gainAP .controller (.const 1))])
            (.cons 3 4 (.seqL [.prim (.gainLife .controller (.const 2)), .prim (.gainAP .controller (.const 1))])
            (.cons 5 6 (.seqL
              [ .prim (.gainResource .controller (.const 2))
              , .prim (.gainAP .controller (.const 2))
              , .grant (.nextAttack CardFilter.any) (.addPower (.const 2)) .thisTurn ])
            .nil)))
            .nop } ] with status := .full }

/-- Remembrance. -/
def WTR_163_Y : CardDef :=
  { draftCard WTR_163_Y_meta []
      (some
        { body := .seqL
            [ .prim (.shuffleZoneIntoDeck .controller .graveyard { types := [.action] } (some 3) false)
            , .prim (.banish .self_ false) ] }) with status := .full }

/-- Shared 3-color helper for Drone of Brutality (replacement: graveyard → deck bottom). -/
def droneOfBrutality (base : CardDef) : CardDef :=
  draftCard base
    [ .replacement .standard (.selfWouldGoToGraveyard .any)
        { body := .prim (.moveCard .self_ .deck .bottom true) } ]

/-- Drone of Brutality Red. -/
def WTR_164_R : CardDef := { droneOfBrutality WTR_164_R_meta with status := .full }
/-- Drone of Brutality Yellow. -/
def WTR_165_Y : CardDef := { droneOfBrutality WTR_165_Y_meta with status := .full }
/-- Drone of Brutality Blue. -/
def WTR_166_B : CardDef := { droneOfBrutality WTR_166_B_meta with status := .full }

/-- Shared 3-color helper for Snatch (onHit draw 1). -/
def snatchCard (base : CardDef) : CardDef :=
  draftCard base
    [ .triggered .onHit false none none { body := .prim (.draw .controller (.const 1)) } ]

/-- Snatch Red. -/
def WTR_167_R : CardDef := { snatchCard WTR_167_R_meta with status := .full }
/-- Snatch Yellow. -/
def WTR_168_Y : CardDef := { snatchCard WTR_168_Y_meta with status := .full }
/-- Snatch Blue. -/
def WTR_169_B : CardDef := { snatchCard WTR_169_B_meta with status := .full }

/-- Energy Potion. -/
def WTR_170_B : CardDef :=
  { draftCard WTR_170_B_meta
      [ .activated .instant false {} [{ cost := .destroySelf }] none false
          { body := .prim (.gainResource .controller (.const 2)) } ] with status := .full }

/-- Potion of Strength. -/
def WTR_171_B : CardDef :=
  { draftCard WTR_171_B_meta
      [ .activated .action false { actionPoints := 1 } [{ cost := .destroySelf }] none true
          { body := .grant (.nextAttack CardFilter.any) (.addPower (.const 2)) .thisTurn } ]
    with status := .full }

/-- Timesnap Potion. -/
def WTR_172_B : CardDef :=
  { draftCard WTR_172_B_meta
      [ .activated .action false { actionPoints := 1 } [{ cost := .destroySelf }] none false
          { body := .prim (.gainAP .controller (.const 2)) } ] with status := .full }

/-- Shared 3-color helper for Sigil of Solace (Instant gain 3/2/1 life). -/
def sigilOfSolace (base : CardDef) (amount : Int) : CardDef :=
  draftCard base []
    (some { body := .prim (.gainLife .controller (.const amount)) })

/-- Sigil of Solace Red. -/
def WTR_173_R : CardDef := { sigilOfSolace WTR_173_R_meta 3 with status := .full }
/-- Sigil of Solace Yellow. -/
def WTR_174_Y : CardDef := { sigilOfSolace WTR_174_Y_meta 2 with status := .full }
/-- Sigil of Solace Blue. -/
def WTR_175_B : CardDef := { sigilOfSolace WTR_175_B_meta 1 with status := .full }

/-- Barraging Brawnhide's static bonus applies while attacking (CR 1.7.4, 6.2). -/
def barragingBrawnhide (base : CardDef) : CardDef :=
  draftCard base
    [ .static_ (some (.defendedByFewerNonEquip 2)) .self_ (.addPower (.const 1)) ]

/-- Barraging Brawnhide Red. -/
def WTR_176_R : CardDef := { barragingBrawnhide WTR_176_R_meta with status := .full }

/-- Barraging Brawnhide Yellow. -/
def WTR_177_Y : CardDef := { barragingBrawnhide WTR_177_Y_meta with status := .full }

/-- Barraging Brawnhide Blue. -/
def WTR_178_B : CardDef := { barragingBrawnhide WTR_178_B_meta with status := .full }

/-- Reveal a card costing at least two resources to pay Demolition Crew's additional cost. -/
def demolitionCrew (base : CardDef) : CardDef :=
  draftCard base [] (some { extraCosts := [{ cost := .revealHandCard { minCost := some 2 } }] })

/-- Demolition Crew Red. -/
def WTR_179_R : CardDef := { demolitionCrew WTR_179_R_meta with status := .full }

/-- Demolition Crew Yellow. -/
def WTR_180_Y : CardDef := { demolitionCrew WTR_180_Y_meta with status := .full }

/-- Demolition Crew Blue. -/
def WTR_181_B : CardDef := { demolitionCrew WTR_181_B_meta with status := .full }

/-- Flock reveals a low-cost card and creates Quicken when it attacks. -/
def flockOfTheFeatherWalkers (base : CardDef) : CardDef :=
  draftCard base
    [ .triggered .onAttack false none none
        { body := .prim (.createToken .controller ⟨"WTR_225"⟩ 1) } ]
    (some { extraCosts := [{ cost := .revealHandCard { maxCost := some 1 } }] })

/-- Flock of the Feather Walkers Red. -/
def WTR_182_R : CardDef := { flockOfTheFeatherWalkers WTR_182_R_meta with status := .full }

/-- Flock of the Feather Walkers Yellow. -/
def WTR_183_Y : CardDef := { flockOfTheFeatherWalkers WTR_183_Y_meta with status := .full }

/-- Flock of the Feather Walkers Blue. -/
def WTR_184_B : CardDef := { flockOfTheFeatherWalkers WTR_184_B_meta with status := .full }

/-- Raging Onslaught Red. -/
def WTR_188_R : CardDef := { WTR_188_R_meta with status := .full }
/-- Raging Onslaught Yellow. -/
def WTR_189_Y : CardDef := { WTR_189_Y_meta with status := .full }
/-- Raging Onslaught Blue. -/
def WTR_190_B : CardDef := { WTR_190_B_meta with status := .full }

/-- Shared 3-color helper for Scar for a Scar (onPlay lessLife → goAgain). -/
def scarForAScar (base : CardDef) : CardDef :=
  draftCard base
    [ .triggered .onPlay false none (some .lessLifeThanOpponent)
        { body := .grant .self_ (.grantKeyword .goAgain) .thisChainLink } ]

/-- Nimble Strike with its optional Nimblism cost. -/
def nimbleStrike (base : CardDef) : CardDef :=
  draftCard base []
    (some
      { extraCosts := [{ cost := .banishFromGraveyard { nameIn := ["Nimblism"] } 1, optional := true }]
        body := .ifThen .additionalCostPaid
          (.seqL
            [ .grant .self_ (.addPower (.const 1)) .thisChainLink
            , .grant .self_ (.grantKeyword .goAgain) .thisChainLink ]) .nop })

/-- Nimble Strike Red. -/
def WTR_185_R : CardDef := { nimbleStrike WTR_185_R_meta with status := .full }

/-- Nimble Strike Yellow. -/
def WTR_186_Y : CardDef := { nimbleStrike WTR_186_Y_meta with status := .full }

/-- Nimble Strike Blue. -/
def WTR_187_B : CardDef := { nimbleStrike WTR_187_B_meta with status := .full }

/-- Scar for a Scar Red. -/
def WTR_191_R : CardDef := { scarForAScar WTR_191_R_meta with status := .full }
/-- Scar for a Scar Yellow. -/
def WTR_192_Y : CardDef := { scarForAScar WTR_192_Y_meta with status := .full }
/-- Scar for a Scar Blue. -/
def WTR_193_B : CardDef := { scarForAScar WTR_193_B_meta with status := .full }

/-- Scour the Battlescape can cycle a hand card when it attacks. -/
def scourTheBattlescape (base : CardDef) : CardDef :=
  draftCard base
    [ .triggered .onAttack false none none
        { body := .ifThen (.zoneEmpty .controller .hand) .nop
            (.may (.prim (.putHandOnDeck .controller .bottom))
              (.prim (.draw .controller (.const 1)))) } ]
    (some
      { body := .ifThen .playedFromArsenal
          (.grant .self_ (.grantKeyword .goAgain) .thisChainLink) .nop })

/-- Scour the Battlescape Red. -/
def WTR_194_R : CardDef := { scourTheBattlescape WTR_194_R_meta with status := .full }

/-- Scour the Battlescape Yellow. -/
def WTR_195_Y : CardDef := { scourTheBattlescape WTR_195_Y_meta with status := .full }

/-- Scour the Battlescape Blue. -/
def WTR_196_B : CardDef := { scourTheBattlescape WTR_196_B_meta with status := .full }

/-- Regurgitating Slog with its optional Sloggism cost. -/
def regurgitatingSlog (base : CardDef) : CardDef :=
  draftCard base []
    (some
      { extraCosts := [{ cost := .banishFromGraveyard { nameIn := ["Sloggism"] } 1, optional := true }]
        body := .ifThen .additionalCostPaid
          (.grant .self_ (.grantKeyword .dominate) .thisChainLink) .nop })

/-- Regurgitating Slog Red. -/
def WTR_197_R : CardDef := { regurgitatingSlog WTR_197_R_meta with status := .full }

/-- Regurgitating Slog Yellow. -/
def WTR_198_Y : CardDef := { regurgitatingSlog WTR_198_Y_meta with status := .full }

/-- Regurgitating Slog Blue. -/
def WTR_199_B : CardDef := { regurgitatingSlog WTR_199_B_meta with status := .full }

/-- Wounded Bull gets +1 power if its controller has less life when playing it. -/
def woundedBull (base : CardDef) : CardDef :=
  draftCard base
    [ .triggered .onPlay false none (some .lessLifeThanOpponent)
        { body := .grant .self_ (.addPower (.const 1)) .thisChainLink } ]

/-- Wounded Bull Red. -/
def WTR_200_R : CardDef := { woundedBull WTR_200_R_meta with status := .full }
/-- Wounded Bull Yellow. -/
def WTR_201_Y : CardDef := { woundedBull WTR_201_Y_meta with status := .full }
/-- Wounded Bull Blue. -/
def WTR_202_B : CardDef := { woundedBull WTR_202_B_meta with status := .full }

/-- Wounding Blow Red. -/
def WTR_203_R : CardDef := { WTR_203_R_meta with status := .full }
/-- Wounding Blow Yellow. -/
def WTR_204_Y : CardDef := { WTR_204_Y_meta with status := .full }
/-- Wounding Blow Blue. -/
def WTR_205_B : CardDef := { WTR_205_B_meta with status := .full }

/-- Shared 3-color helper for Pummel (per-mode `ModeSpec` targets: club/hammer vs cost ≥2 attack). -/
def pummelCard (base : CardDef) (bonus : Int) : CardDef :=
  draftCard base []
    (some
      { modes :=
          [ { targets := [{ kind := .weaponAttack, filter := { anySubtypes := [.club, .hammer] } }]
              body := .grant (.obj (.slot 0)) (.addPower (.const bonus)) .thisChainLink }
          , { targets := [{ kind := .attackAction, filter := { minCost := some 2 } }]
              body := .seqL
                [ .grant (.obj (.slot 0)) (.addPower (.const bonus)) .thisChainLink
                , .grant (.obj (.slot 0))
                    (.grantTrigger .onHitHero none
                      (.prim (.discardChoice .defendingHero CardFilter.any (.const 1))))
                    .thisChainLink ] } ] })

/-- Pummel Red. -/
def WTR_206_R : CardDef := { pummelCard WTR_206_R_meta 4 with status := .full }
/-- Pummel Yellow. -/
def WTR_207_Y : CardDef := { pummelCard WTR_207_Y_meta 3 with status := .full }
/-- Pummel Blue. -/
def WTR_208_B : CardDef := { pummelCard WTR_208_B_meta 2 with status := .full }

/-- Prepare a next attack action card with Illusionist and Phantasm, keeping its other supertypes. -/
def illusionistAttackPreparation (base : CardDef) (power : ContinuousMod)
    (destruction : Option Effect := none) : CardDef :=
  let scope := ModScope.nextCardPlayed CardFilter.attackAction
  let prepare (modifier : ContinuousMod) := Effect.grant scope modifier .thisTurn
  let extra := destruction.toList.map (fun body => prepare (.grantTrigger .onDestroy none body))
  draftCard base [] (some { body := .seqL ([
    prepare (.nextPlayedCardSupertype (.class_ .illusionist)), prepare power,
    prepare (.grantKeyword .phantasm) ] ++ extra) })

/-- Shared 3-color helper for Razor Reflex (per-mode `ModeSpec` targets: dagger/sword vs cost ≤1 attack). -/
def razorReflex (base : CardDef) (bonus : Int) : CardDef :=
  draftCard base []
    (some
      { modes :=
          [ { targets := [{ kind := .weaponAttack, filter := { anySubtypes := [.dagger, .sword] } }]
              body := .grant (.obj (.slot 0)) (.addPower (.const bonus)) .thisChainLink }
          , { targets := [{ kind := .attackAction, filter := { maxCost := some 1 } }]
              body := .seqL
                [ .grant (.obj (.slot 0)) (.addPower (.const bonus)) .thisChainLink
                , .grant (.obj (.slot 0))
                    (.grantTrigger .onHit none
                      (.grant .self_ (.grantKeyword .goAgain) .thisChainLink))
                    .thisChainLink ] } ] })

/-- Razor Reflex Red. -/
def WTR_209_R : CardDef := { razorReflex WTR_209_R_meta 3 with status := .full }
/-- Razor Reflex Yellow. -/
def WTR_210_Y : CardDef := { razorReflex WTR_210_Y_meta 2 with status := .full }
/-- Razor Reflex Blue. -/
def WTR_211_B : CardDef := { razorReflex WTR_211_B_meta 1 with status := .full }

/-- Add one defense to Unmovable when it resolves after being played from arsenal. -/
def unmovable (base : CardDef) : CardDef :=
  draftCard base []
    (some
      { body := .ifThen .playedFromArsenal
          (.grant .self_ (.addDefense (.const 1)) .thisChainLink) .nop })

/-- Unmovable Red. -/
def WTR_212_R : CardDef := { unmovable WTR_212_R_meta with status := .full }
/-- Unmovable Yellow. -/
def WTR_213_Y : CardDef := { unmovable WTR_213_Y_meta with status := .full }
/-- Unmovable Blue. -/
def WTR_214_B : CardDef := { unmovable WTR_214_B_meta with status := .full }

/-- Shared 3-color helper for Sink Below (may put hand card on deck bottom; if done, draw 1). -/
def sinkBelow (base : CardDef) : CardDef :=
  let swapAndDraw : Effect := .may
    (.prim (.putHandOnDeck .controller .bottom))
    (.prim (.draw .controller (.const 1)))
  draftCard base []
    (some { body := .ifThen (.zoneEmpty .controller .hand) .nop swapAndDraw })

/-- Sink Below Red. -/
def WTR_215_R : CardDef := { sinkBelow WTR_215_R_meta with status := .full }
/-- Sink Below Yellow. -/
def WTR_216_Y : CardDef := { sinkBelow WTR_216_Y_meta with status := .full }
/-- Sink Below Blue. -/
def WTR_217_B : CardDef := { sinkBelow WTR_217_B_meta with status := .full }

/-- Give power to the next attack action card played this turn that meets the cost filter. -/
def nextAttackCardPower (base : CardDef) (filter : CardFilter) (bonus : Int) : CardDef :=
  draftCard base []
    (some { body := .grant (.nextCardPlayed filter) (.addPower (.const bonus)) .thisTurn })

/-- Add power while an attack was played from arsenal. -/
def arsenalAttackPower (card : CardDef) (bonus : Int) : CardDef :=
  draftCard card [.static_ (some .playedFromArsenal) .self_ (.addPower (.const bonus))]

/-- Give power to the next matching card attack or attack-proxy this turn. -/
def nextMatchingAttackPower (base : CardDef) (filter : CardFilter) (bonus : Int) : CardDef :=
  draftCard base []
    (some { body := .grant (.nextAttack filter) (.addPower (.const bonus)) .thisTurn })

/-- Nimblism Red. -/
def WTR_218_R : CardDef := { nextAttackCardPower WTR_218_R_meta { maxCost := some 1 } 3 with status := .full }
/-- Nimblism Yellow. -/
def WTR_219_Y : CardDef := { nextAttackCardPower WTR_219_Y_meta { maxCost := some 1 } 2 with status := .full }
/-- Nimblism Blue. -/
def WTR_220_B : CardDef := { nextAttackCardPower WTR_220_B_meta { maxCost := some 1 } 1 with status := .full }
/-- Sloggism Red. -/
def WTR_221_R : CardDef := { nextAttackCardPower WTR_221_R_meta { minCost := some 2 } 6 with status := .full }
/-- Sloggism Yellow. -/
def WTR_222_Y : CardDef := { nextAttackCardPower WTR_222_Y_meta { minCost := some 2 } 5 with status := .full }
/-- Sloggism Blue. -/
def WTR_223_B : CardDef := { nextAttackCardPower WTR_223_B_meta { minCost := some 2 } 4 with status := .full }

/-- Cracked Bauble, a yellow Gem used to fill Limited decks (TRP 8.2). -/
def WTR_224_Y : CardDef :=
  { WTR_224_Y_meta with front := { WTR_224_Y_meta.front with subtypes := [.gem] }, status := .full }

/-- Quicken Token. -/
def WTR_225 : CardDef :=
  { draftCard WTR_225_meta
      [ .triggered .onPlayAttackOrWeapon false none none
          { body := .seqL
              [ .prim (.destroy .self_)
              , .grant (.obj .currentAttack) (.grantKeyword .goAgain) .thisChainLink ] } ]
    with status := .full }

/-! ## Merged WTR card list (all 226 logical cards) -/

/-- All WTR cards with handwritten overrides. -/
def draftedCards : List CardDef :=
  [ WTR_000_B
  , WTR_001, WTR_002, WTR_003, WTR_004, WTR_005, WTR_006_R, WTR_007_Y, WTR_008_B, WTR_009_B, WTR_010_Y
  , WTR_011_R, WTR_012_Y, WTR_013_B, WTR_014_R, WTR_015_Y, WTR_016_B
  , WTR_017_R, WTR_018_Y, WTR_019_B, WTR_020_R, WTR_021_Y, WTR_022_B
  , WTR_023_R, WTR_024_Y, WTR_025_B, WTR_026_R, WTR_027_Y, WTR_028_B, WTR_029_R, WTR_030_Y, WTR_031_B
  , WTR_032_R, WTR_033_Y, WTR_034_B, WTR_035_R, WTR_036_Y, WTR_037_B
  , WTR_038, WTR_039, WTR_040, WTR_041, WTR_042, WTR_043_R, WTR_044_R, WTR_045_B, WTR_046_Y, WTR_047_B
  , WTR_048_R, WTR_049_Y, WTR_050_B, WTR_051_R, WTR_052_Y, WTR_053_B
  , WTR_054_R, WTR_055_Y, WTR_056_B, WTR_057_R, WTR_058_Y, WTR_059_B, WTR_060_R
  , WTR_061_Y, WTR_062_B, WTR_063_R, WTR_064_Y, WTR_065_B
  , WTR_066_R, WTR_067_Y, WTR_068_B, WTR_069_R, WTR_070_Y, WTR_071_B, WTR_072_R, WTR_073_Y, WTR_074_B, WTR_075
  , WTR_076, WTR_077, WTR_078, WTR_079, WTR_080, WTR_081_B, WTR_082_R, WTR_083_Y, WTR_084_Y, WTR_085_R
  , WTR_086_R, WTR_087_Y, WTR_088_B, WTR_089_R, WTR_090_Y, WTR_091_B, WTR_092_R, WTR_093_Y, WTR_094_B
  , WTR_095_R, WTR_096_Y, WTR_097_B
  , WTR_098_R, WTR_099_Y, WTR_100_B, WTR_101_R, WTR_102_Y, WTR_103_B
  , WTR_104_R, WTR_105_Y, WTR_106_B
  , WTR_107_R, WTR_108_Y, WTR_109_B, WTR_110_R, WTR_111_Y, WTR_112_B
  , WTR_113, WTR_114, WTR_115, WTR_116, WTR_117, WTR_118_B, WTR_119_R, WTR_120_R, WTR_121_Y, WTR_122_Y
  , WTR_123_R, WTR_124_Y, WTR_125_B, WTR_126_R, WTR_127_Y, WTR_128_B, WTR_129_R, WTR_130_Y, WTR_131_B, WTR_132_R, WTR_133_Y, WTR_134_B, WTR_135_R, WTR_136_Y, WTR_137_B, WTR_138_R, WTR_139_Y, WTR_140_B
  , WTR_141_R, WTR_142_Y, WTR_143_B, WTR_144_R, WTR_145_Y, WTR_146_B, WTR_147_R, WTR_148_Y, WTR_149_B
  , WTR_150, WTR_151, WTR_152, WTR_153, WTR_154, WTR_155, WTR_156, WTR_157, WTR_158
  , WTR_159_R, WTR_160_Y, WTR_161_B, WTR_162_B, WTR_163_Y
  , WTR_164_R, WTR_165_Y, WTR_166_B, WTR_167_R, WTR_168_Y, WTR_169_B, WTR_170_B, WTR_171_B, WTR_172_B
  , WTR_173_R, WTR_174_Y, WTR_175_B, WTR_176_R, WTR_177_Y, WTR_178_B, WTR_179_R, WTR_180_Y, WTR_181_B, WTR_182_R, WTR_183_Y, WTR_184_B
  , WTR_185_R, WTR_186_Y, WTR_187_B, WTR_188_R, WTR_189_Y, WTR_190_B
  , WTR_191_R, WTR_192_Y, WTR_193_B, WTR_194_R, WTR_195_Y, WTR_196_B
  , WTR_197_R, WTR_198_Y, WTR_199_B, WTR_200_R, WTR_201_Y, WTR_202_B
  , WTR_203_R, WTR_204_Y, WTR_205_B
  , WTR_206_R, WTR_207_Y, WTR_208_B, WTR_209_R, WTR_210_Y, WTR_211_B
  , WTR_212_R, WTR_213_Y, WTR_214_B, WTR_215_R, WTR_216_Y, WTR_217_B
  , WTR_218_R, WTR_219_Y, WTR_220_B, WTR_221_R, WTR_222_Y, WTR_223_B, WTR_224_Y, WTR_225 ]

/-- Complete list of all 226 WTR logical cards with drafted IR overrides applied. -/
def wtrCards : List CardDef :=
  allMeta.map fun base =>
    match draftedCards.find? (fun c => c.id == base.id) with
    | some drafted => drafted
    | none => base

end FabCards.WTR

end

module

public import FabCards.ARC.Meta

@[expose] public section

namespace FabCards.ARC

open Fab

/-- Eye of Ophidia (ARC000). -/
def ARC_000_B : CardDef :=
  { Meta.ARC_000_B_meta with
    front := {
      Meta.ARC_000_B_meta.front with
      abilities := [.triggered .onPitch false none none { body := .prim (.opt .controller 2) }] }
    status := .full }

/-- The item Dash may start with (CR 4.1.5b). -/
def dashSetupAbility : Ability :=
  .setupPermanent { supertypes := [.class_ .mechanologist], subtypes := [.item], maxCost := some 2 }

/-- Dash, Inventor Extraordinaire (ARC001). -/
def ARC_001 : CardDef :=
  { Meta.ARC_001_meta with
    front := { Meta.ARC_001_meta.front with abilities := [dashSetupAbility] }
    status := .full }

/-- Dash (ARC002). -/
def ARC_002 : CardDef :=
  { Meta.ARC_002_meta with
    front := { Meta.ARC_002_meta.front with abilities := [dashSetupAbility] }
    status := .full }

/-- An action that loads a steam counter only when its source is empty. -/
def loadSteamAbility : Ability :=
  .activated .action false { actionPoints := 1, resources := 1 } [] none true
    { body := .ifThen (.sourceCounterLt .steam 1)
        (.prim (.addCounter .self_ .steam (.const 1))) .nop }

/-- Teklo Plasma Pistol (ARC003). -/
def ARC_003 : CardDef :=
  { Meta.ARC_003_meta with
    front := { Meta.ARC_003_meta.front with
      abilities :=
        [ .activated .action false { actionPoints := 1 } [{ cost := .removeCounters .steam 1 }] none false
            { body := .prim .weaponAttack }
        , loadSteamAbility ] }
    status := .full }

/-- Teklo Foundry Heart (ARC004). -/
def ARC_004 : CardDef :=
  { Meta.ARC_004_meta with
    front := { Meta.ARC_004_meta.front with
      abilities :=
        [ .activated .action true { actionPoints := 1, resources := 1 } [] (some (.boostedThisTurn 1)) true
            { body := .bindBanishTopCount .controller 2 { supertypes := [.class_ .mechanologist] } ⟨0⟩
                (.prim (.gainResource .controller (.varVal ⟨0⟩))) } ] }
    status := .full }

/-- Achilles Accelerator (ARC005). -/
def ARC_005 : CardDef :=
  { Meta.ARC_005_meta with
    front := { Meta.ARC_005_meta.front with
      abilities :=
        [ .activated .instant false {} [{ cost := .destroySelf }] (some (.boostedThisTurn 1)) false
            { body := .prim (.gainAP .controller (.const 1)) } ] }
    status := .full }

/-- High Octane (ARC006). -/
def ARC_006_R : CardDef :=
  { Meta.ARC_006_R_meta with
    front := { Meta.ARC_006_R_meta.front with
      playEffect := some {
        body := .seqL
          [ .onBoostThisTurn (.prim (.gainAP .controller (.const 1)))
          , .prim (.draw .controller (.const 1)) ] } }
    status := .full }

/-- Teklo Core (ARC007). -/
def ARC_007_B : CardDef :=
  { Meta.ARC_007_B_meta with
    front := { Meta.ARC_007_B_meta.front with
      entryCounters := [(.steam, 2)]
      abilities :=
        [ .triggered (.onCountersEmptied .steam) false none none
            { body := .prim (.destroy .self_) }
        , .triggered .onStartOfActionPhase false none none
            { body := .seqL
                [ .prim (.removeCounter .self_ .steam (.const 1))
                , .prim (.gainResource .controller (.const 2)) ] } ] }
    status := .full }

/-- Maximum Velocity (ARC008). -/
def ARC_008_R : CardDef :=
  { Meta.ARC_008_R_meta with
    front := { Meta.ARC_008_R_meta.front with playRequirement := some (.boostedAtLeast 3) }
    status := .full }

/-- Spark of Genius (ARC009). -/
def ARC_009_Y : CardDef :=
  { Meta.ARC_009_Y_meta with
    front := { Meta.ARC_009_Y_meta.front with
      playEffect := some {
        body := .seqL
          [ .prim (.searchDeck .controller { supertypes := [.class_ .mechanologist], subtypes := [.item] }
                (some 1) .arena true none true (some .xValue))
          , .ifThen (.boostedThisTurn 1) (.prim (.draw .controller (.const 1))) .nop ] } }
    status := .full }

/-- Induction Chamber (ARC010). -/
def ARC_010_R : CardDef :=
  { Meta.ARC_010_R_meta with
    front := { Meta.ARC_010_R_meta.front with
      abilities :=
        [ loadSteamAbility
        , .activated .attackReaction true {} [{ cost := .removeCounters .steam 1 }] none false
            { targets :=
                [{ kind := .weaponAttack
                   filter := { supertypes := [.class_ .mechanologist], subtypes := [.pistol] } }]
              body := .grant (.obj (.slot 0)) (.grantKeyword .goAgain) .thisChainLink } ] }
    status := .full }

/-- A hit sets a modifier for the controller's next attack this turn. -/
def pedalToTheMetal (base : CardDef) : CardDef :=
  { base with
    front := { base.front with
      abilities := [.triggered .onHit false none none
        { body := .grant (.nextAttack {}) (.grantKeyword .dominate) .thisTurn }] } }

/-- Pedal to the Metal (ARC011). -/
def ARC_011_R : CardDef := { pedalToTheMetal Meta.ARC_011_R_meta with status := .full }

/-- Pedal to the Metal (ARC012). -/
def ARC_012_Y : CardDef := { pedalToTheMetal Meta.ARC_012_Y_meta with status := .full }

/-- Pedal to the Metal (ARC013). -/
def ARC_013_B : CardDef := { pedalToTheMetal Meta.ARC_013_B_meta with status := .full }

/-- Formalize optional item placement and the additional entry counter after a boost. -/
def pourTheMold (base : CardDef) (maxCost : Nat) : CardDef :=
  let place (counter : Option CounterKind) :=
    Effect.prim (.putHandPermanent .controller
      { supertypes := [.class_ .mechanologist], subtypes := [.item], maxCost := some maxCost } counter)
  { base with front := { base.front with
      playEffect := some { body := .ifThen (.boostedThisTurn 1) (place (some .steam)) (place none) } } }

/-- Pour the Mold (ARC014). -/
def ARC_014_R : CardDef := { pourTheMold Meta.ARC_014_R_meta 0 with status := .full }

/-- Pour the Mold (ARC015). -/
def ARC_015_Y : CardDef := { pourTheMold Meta.ARC_015_Y_meta 1 with status := .full }

/-- Pour the Mold (ARC016). -/
def ARC_016_B : CardDef := { pourTheMold Meta.ARC_016_B_meta 2 with status := .full }

/-- Aether Sink (ARC017). -/
def ARC_017_Y : CardDef :=
  { Meta.ARC_017_Y_meta with
    front := { Meta.ARC_017_Y_meta.front with
      entryCounters := [(.steam, 1)]
      abilities :=
        [ loadSteamAbility
        , .activated .instant false {} [{ cost := .removeCounters .steam 1 }] none false
            { body := .grant .self_ (.grantKeyword (.arcaneBarrier 2)) .thisTurn } ] }
    status := .full }

/-- Cognition Nodes (ARC018). -/
def ARC_018_B : CardDef :=
  { Meta.ARC_018_B_meta with
    front := { Meta.ARC_018_B_meta.front with
      abilities :=
        [ loadSteamAbility
        , .activated .attackReaction true {} [{ cost := .removeCounters .steam 1 }] none false
            { targets := [{ kind := .attackAction }]
              body := .grant (.obj (.slot 0))
                (.grantTrigger .onHit none (.prim (.moveCard .self_ .deck .bottom true)))
                .thisCombatChain } ] }
    status := .full }

/-- Convection Amplifier (ARC019). -/
def ARC_019_R : CardDef :=
  { Meta.ARC_019_R_meta with
    front := { Meta.ARC_019_R_meta.front with
      entryCounters := [(.steam, 2)]
      abilities :=
        [ .triggered (.onCountersEmptied .steam) false none none
            { body := .prim (.destroy .self_) }
        , .activated .action false { actionPoints := 1 } [{ cost := .removeCounters .steam 1 }] none true
            { body := .grant (.nextAttack { types := [.action], subtypes := [.attack] })
                (.grantKeyword .dominate) .thisTurn } ] }
    status := .full }

/-- Formalize an attack that returns to its owner's deck if it hits. -/
def overLoop (base : CardDef) : CardDef :=
  { base with front := { base.front with
    abilities := [.triggered .onHit false none none
      { body := .prim (.moveCard .self_ .deck .bottom true) }] } }

/-- Over Loop (ARC020). -/
def ARC_020_R : CardDef := { overLoop Meta.ARC_020_R_meta with status := .full }

/-- Over Loop (ARC021). -/
def ARC_021_Y : CardDef := { overLoop Meta.ARC_021_Y_meta with status := .full }

/-- Over Loop (ARC022). -/
def ARC_022_B : CardDef := { overLoop Meta.ARC_022_B_meta with status := .full }

/-- Throttle (ARC023). -/
def ARC_023_R : CardDef := { Meta.ARC_023_R_meta with status := .full }

/-- Throttle (ARC024). -/
def ARC_024_Y : CardDef := { Meta.ARC_024_Y_meta with status := .full }

/-- Throttle (ARC025). -/
def ARC_025_B : CardDef := { Meta.ARC_025_B_meta with status := .full }

/-- Zero to Sixty (ARC026). -/
def ARC_026_R : CardDef := { Meta.ARC_026_R_meta with status := .full }

/-- Zero to Sixty (ARC027). -/
def ARC_027_Y : CardDef := { Meta.ARC_027_Y_meta with status := .full }

/-- Zero to Sixty (ARC028). -/
def ARC_028_B : CardDef := { Meta.ARC_028_B_meta with status := .full }

/-- Zipper Hit (ARC029). -/
def ARC_029_R : CardDef := { Meta.ARC_029_R_meta with status := .full }

/-- Zipper Hit (ARC030). -/
def ARC_030_Y : CardDef := { Meta.ARC_030_Y_meta with status := .full }

/-- Zipper Hit (ARC031). -/
def ARC_031_B : CardDef := { Meta.ARC_031_B_meta with status := .full }

/-- Formalize the next attack's power modifier and conditional opt. -/
def lockedAndLoaded (base : CardDef) (bonus : Int) : CardDef :=
  let attacks : CardFilter :=
    { supertypes := [.class_ .mechanologist]
      types := [.action]
      subtypes := [.attack] }
  { base with front := { base.front with
    playEffect := some {
      body := .seqL
        [ .grant (.nextAttack attacks) (.addPower (.const bonus)) .thisTurn
        , .ifThen (.boostedThisTurn 1) (.prim (.opt .controller 1)) .nop ] } } }

/-- Locked and Loaded (ARC032). -/
def ARC_032_R : CardDef := { lockedAndLoaded Meta.ARC_032_R_meta 3 with status := .full }

/-- Locked and Loaded (ARC033). -/
def ARC_033_Y : CardDef := { lockedAndLoaded Meta.ARC_033_Y_meta 2 with status := .full }

/-- Locked and Loaded (ARC034). -/
def ARC_034_B : CardDef := { lockedAndLoaded Meta.ARC_034_B_meta 1 with status := .full }

/-- Dissipation Shield (ARC035). -/
def ARC_035_Y : CardDef :=
  let destroy := Effect.prim (.destroy .self_)
  let spend := Effect.prim (.removeCounter .self_ .steam (.const 1))
  { Meta.ARC_035_Y_meta with
    front := { Meta.ARC_035_Y_meta.front with
      entryCounters := [(.steam, 4)]
      abilities :=
        [ .triggered .onStartOfActionPhase false none none
            { body := .ifThen (.sourceCounterLt .steam 1) destroy (.chooseOneL [spend, destroy]) }
        , .activated .instant false {} [{ cost := .destroySelf }] none false
            { body := .prim (.preventDamageOnce .controller (.sourceCounterCount .steam)) } ] }
    status := .full }

/-- Hyper Driver stores steam and converts it into a resource once per turn when Boost is paid. -/
def hyperDriver (base : CardDef) (steam : Nat) : CardDef :=
  { base with
    front := { base.front with
      entryCounters := [(.steam, steam)]
      abilities :=
        [ .triggered (.onCountersEmptied .steam) false none none
            { body := .prim (.destroy .self_) }
        , .triggered .onBoost true none none
            { body := .seqL
                [ .prim (.removeCounter .self_ .steam (.const 1))
                , .prim (.gainResource .controller (.const 1)) ] } ] } }

/-- Hyper Driver (ARC036). -/
def ARC_036_R : CardDef := { hyperDriver Meta.ARC_036_R_meta 3 with status := .full }

/-- Optekal Monocle (ARC037). -/
def ARC_037_B : CardDef :=
  { Meta.ARC_037_B_meta with
    front := { Meta.ARC_037_B_meta.front with
      entryCounters := [(.steam, 5)]
      abilities :=
        [ .triggered (.onCountersEmptied .steam) false none none
            { body := .prim (.destroy .self_) }
        , .activated .action false { actionPoints := 1 } [{ cost := .removeCounters .steam 1 }] none true
            { body := .prim (.opt .controller 1) } ] }
    status := .full }

/-- The arsenal activation shared by the adult and young Azalea heroes. -/
def azaleaArsenalAbility : Ability :=
  .activated .action true { actionPoints := 1 } [] none true
    { body := .prim (.cycleArsenal .controller .arrow .dominate) }

/-- Azalea, Ace in the Hole (ARC038). -/
def ARC_038 : CardDef :=
  { Meta.ARC_038_meta with
    front := { Meta.ARC_038_meta.front with abilities := [azaleaArsenalAbility] }
    status := .full }

/-- Azalea (ARC039). -/
def ARC_039 : CardDef :=
  { Meta.ARC_039_meta with
    front := { Meta.ARC_039_meta.front with abilities := [azaleaArsenalAbility] }
    status := .full }

/-- Death Dealer (ARC040). -/
def ARC_040 : CardDef :=
  { Meta.ARC_040_meta with
    front := { Meta.ARC_040_meta.front with
      abilities := [ .activated .action true { actionPoints := 1, resources := 1 } [] none true
        { body := .ifThen (.zoneEmpty .controller .arsenal)
            (.prim (.putHandArsenal .controller { subtypes := [.arrow] } true)) .nop } ] }
    status := .full }

/-- Skullbone Crosswrap (ARC041). -/
def ARC_041 : CardDef :=
  { Meta.ARC_041_meta with
    front := { Meta.ARC_041_meta.front with
      abilities := [ .activated .action true { actionPoints := 1 } [{ cost := .turnArsenalFaceUp }] none true
        { body := .prim (.opt .controller 1) } ] }
    status := .full }

/-- Bull's Eye Bracers (ARC042). -/
def ARC_042 : CardDef :=
  { Meta.ARC_042_meta with
    front := { Meta.ARC_042_meta.front with
      abilities := [ .activated .action false { actionPoints := 1 } [{ cost := .destroySelf }] none true
        { body := .ifThen (.zoneEmpty .controller .arsenal)
            (.prim (.putHandArsenal .controller { subtypes := [.arrow] } false (some 1))) .nop } ] }
    status := .full }

/-- Red in the Ledger (ARC043). -/
def ARC_043_R : CardDef :=
  { Meta.ARC_043_R_meta with
    front := { Meta.ARC_043_R_meta.front with
      abilities := [ .triggered .onHitHero false none none
        { body := .grant (.playerActionsAndAttacks .defendingHero) (.limitActions 1) .nextActionPhase } ] }
    status := .full }

/-- Three of a Kind (ARC044). -/
def ARC_044_R : CardDef :=
  let body := Effect.seqL
    [ .prim (.draw .controller (.const 3))
    , .grant (.player .controller) .onlyPlayFromArsenal .thisTurn ]
  { Meta.ARC_044_R_meta with
    front := { Meta.ARC_044_R_meta.front with playEffect := some { body } }
    status := .full }

/-- Endless Arrow (ARC045). -/
def ARC_045_R : CardDef :=
  { Meta.ARC_045_R_meta with
    front := { Meta.ARC_045_R_meta.front with
      abilities := [ .triggered .onHit false none none
        { body := .prim (.moveCard .self_ .hand .top false) } ] }
    status := .full }

/-- Nock the Deathwhistle (ARC046). -/
def ARC_046_B : CardDef :=
  let body := Effect.seqL
    [ .prim (.searchDeckToTop .controller { subtypes := [.arrow] })
    , .prim (.reload .controller) ]
  { Meta.ARC_046_B_meta with
    front := { Meta.ARC_046_B_meta.front with playEffect := some { body } }
    status := .full }

/-- Rapid Fire (ARC047). -/
def ARC_047_Y : CardDef :=
  let body := Effect.seqL
    [ .grant (.allMatching .controller { subtypes := [.arrow] }) (.grantKeyword .goAgain) .thisTurn
    , .prim (.reload .controller) ]
  { Meta.ARC_047_Y_meta with
    front := { Meta.ARC_047_Y_meta.front with keywords := [.goAgain], playEffect := some { body } }
    status := .full }

/-- A Take Cover defense reaction reloads during resolution. -/
def takeCover (card : CardDef) : CardDef :=
  { card with
    front := { card.front with playEffect := some { body := .prim (.reload .controller) } } }

/-- Take Cover (ARC048). -/
def ARC_048_R : CardDef := { takeCover Meta.ARC_048_R_meta with status := .full }

/-- Take Cover (ARC049). -/
def ARC_049_Y : CardDef := { takeCover Meta.ARC_049_Y_meta with status := .full }

/-- Take Cover (ARC050). -/
def ARC_050_B : CardDef := { takeCover Meta.ARC_050_B_meta with status := .full }

/-- Silver the Tip looks at its pitch-specific number of cards before loading an arrow. -/
def silverTheTip (card : CardDef) (count : Nat) : CardDef :=
  let body := Effect.prim (.lookDeckToArsenal .controller count { subtypes := [.arrow] })
  { card with
    front := { card.front with playEffect := some { body } } }

/-- Silver the Tip (ARC051). -/
def ARC_051_R : CardDef := { silverTheTip Meta.ARC_051_R_meta 4 with status := .full }

/-- Silver the Tip (ARC052). -/
def ARC_052_Y : CardDef := { silverTheTip Meta.ARC_052_Y_meta 3 with status := .full }

/-- Silver the Tip (ARC053). -/
def ARC_053_B : CardDef := { silverTheTip Meta.ARC_053_B_meta 2 with status := .full }

/-- Take Aim modifies the next Ranger attack action that is played and then reloads. -/
def takeAim (card : CardDef) (power : Int) : CardDef :=
  let filter := { CardFilter.attackAction with supertypes := [.class_ .ranger] }
  let body := Effect.seqL
    [ .grant (.nextCardPlayed filter) (.addPower (.const power)) .thisTurn
    , .prim (.reload .controller) ]
  { card with
    front := { card.front with playEffect := some { body } } }

/-- Take Aim (ARC054). -/
def ARC_054_R : CardDef := { takeAim Meta.ARC_054_R_meta 3 with status := .full }

/-- Take Aim (ARC055). -/
def ARC_055_Y : CardDef := { takeAim Meta.ARC_055_Y_meta 2 with status := .full }

/-- Take Aim (ARC056). -/
def ARC_056_B : CardDef := { takeAim Meta.ARC_056_B_meta 1 with status := .full }

/-- Head Shot gets a turn-scoped power bonus when it enters arsenal face up. -/
def headShot (card : CardDef) : CardDef :=
  let ability := Ability.triggered .onArsenalFaceUp false none none
    { body := .grant .self_ (.addPower (.const 2)) .thisTurn }
  { card with
    front := { card.front with abilities := [ability] } }

/-- Head Shot (ARC057). -/
def ARC_057_R : CardDef := { headShot Meta.ARC_057_R_meta with status := .full }

/-- Head Shot (ARC058). -/
def ARC_058_Y : CardDef := { headShot Meta.ARC_058_Y_meta with status := .full }

/-- Head Shot (ARC059). -/
def ARC_059_B : CardDef := { headShot Meta.ARC_059_B_meta with status := .full }

/-- Hamstring Shot makes the defending hero’s first attack next turn cost an extra resource. -/
def hamstringShot (card : CardDef) : CardDef :=
  let ability := Ability.triggered .onHitHero false none none
    { body := .grant (.firstAttackNextTurn .defendingHero) (.modifyCost 1) .untilEndOfNextTurn }
  { card with
    front := { card.front with abilities := [ability] } }

/-- Hamstring Shot (ARC060). -/
def ARC_060_R : CardDef := { hamstringShot Meta.ARC_060_R_meta with status := .full }

/-- Hamstring Shot (ARC061). -/
def ARC_061_Y : CardDef := { hamstringShot Meta.ARC_061_Y_meta with status := .full }

/-- Hamstring Shot (ARC062). -/
def ARC_062_B : CardDef := { hamstringShot Meta.ARC_062_B_meta with status := .full }

/-- Ridge Rider Shot opts when it enters arsenal face up. -/
def ridgeRiderShot (card : CardDef) : CardDef :=
  let ability := Ability.triggered .onArsenalFaceUp false none none
    { body := .prim (.opt .controller 1) }
  { card with
    front := { card.front with abilities := [ability] } }

/-- Ridge Rider Shot (ARC063). -/
def ARC_063_R : CardDef := { ridgeRiderShot Meta.ARC_063_R_meta with status := .full }

/-- Ridge Rider Shot (ARC064). -/
def ARC_064_Y : CardDef := { ridgeRiderShot Meta.ARC_064_Y_meta with status := .full }

/-- Ridge Rider Shot (ARC065). -/
def ARC_065_B : CardDef := { ridgeRiderShot Meta.ARC_065_B_meta with status := .full }

/-- Salvage Shot (ARC066). -/
def ARC_066_R : CardDef := { overLoop Meta.ARC_066_R_meta with status := .full }

/-- Salvage Shot (ARC067). -/
def ARC_067_Y : CardDef := { overLoop Meta.ARC_067_Y_meta with status := .full }

/-- Salvage Shot (ARC068). -/
def ARC_068_B : CardDef := { overLoop Meta.ARC_068_B_meta with status := .full }

/-- Searing Shot causes a distinct life loss after a hero is hit. -/
def searingShot (card : CardDef) : CardDef :=
  let ability := Ability.triggered .onHitHero false none none
    { body := .prim (.loseLife .defendingHero (.const 1)) }
  { card with
    front := { card.front with abilities := [ability] } }

/-- Searing Shot (ARC069). -/
def ARC_069_R : CardDef := { searingShot Meta.ARC_069_R_meta with status := .full }

/-- Searing Shot (ARC070). -/
def ARC_070_Y : CardDef := { searingShot Meta.ARC_070_Y_meta with status := .full }

/-- Searing Shot (ARC071). -/
def ARC_071_B : CardDef := { searingShot Meta.ARC_071_B_meta with status := .full }

/-- Sic 'Em Shot (ARC072). -/
def ARC_072_R : CardDef := { Meta.ARC_072_R_meta with status := .full }

/-- Sic 'Em Shot (ARC073). -/
def ARC_073_Y : CardDef := { Meta.ARC_073_Y_meta with status := .full }

/-- Sic 'Em Shot (ARC074). -/
def ARC_074_B : CardDef := { Meta.ARC_074_B_meta with status := .full }

/-- Rule-defined token shared by Runeblade effects (CR 8.6.3). -/
def runechantToken : CardDef :=
  let body := Effect.seqL
    [ .prim (.destroy .self_), .prim (.arcaneDamageToMany (.runechant (.ownerOfSlot 0))) ]
  let ability := Ability.triggered .onPlayAttackOrWeapon false none none
    { targets := [{ kind := .opposingHero }], body }
  { Meta.ARC_112_meta with
    front := { Meta.ARC_112_meta.front with abilities := [ability] }
    status := .full }

/-- Viserai creates Runechant after playing a Runeblade card with a prior non-attack action. -/
def viserai (card : CardDef) : CardDef :=
  let ability := Ability.triggered (.onPlayCard { supertypes := [.class_ .runeblade] }) false none
    (some .nonAttackActionPlayedThisTurn)
    { body := .prim (.createToken .controller runechantToken.id 1) }
  { card with front := { card.front with abilities := [ability] } }

/-- Viserai, Rune Blood (ARC075). -/
def ARC_075 : CardDef := { viserai Meta.ARC_075_meta with status := .full }

/-- Viserai (ARC076). -/
def ARC_076 : CardDef := { viserai Meta.ARC_076_meta with status := .full }

/-- Nebula Blade (ARC077). -/
def ARC_077 : CardDef :=
  { Meta.ARC_077_meta with
    front := { Meta.ARC_077_meta.front with abilities :=
      [ .activated .action true { actionPoints := 1, resources := 2 } [] none false
          { body := .prim .weaponAttack }
      , .static_ (some .nonAttackActionPlayedThisTurn) .self_ (.addPower (.const 3))
      , .triggered .onHit false none none
          { body := .prim (.createToken .controller runechantToken.id 1) } ] }
    status := .full }

/-- Grasp of the Arknight (ARC078). -/
def ARC_078 : CardDef :=
  { Meta.ARC_078_meta with
    front := { Meta.ARC_078_meta.front with abilities :=
      [ .activated .action true { actionPoints := 1, resources := 2 }
          [{ cost := .resourcePerRunechant }] none true
          { body := .prim (.createToken .controller runechantToken.id 1) } ] }
    status := .full }

/-- Crown of Dichotomy (ARC079). -/
def ARC_079 : CardDef :=
  let runebladeAction : CardFilter := { types := [.action], supertypes := [.class_ .runeblade] }
  let attack : TargetSpec :=
    { kind := .cardInZone .controller .graveyard, filter := { runebladeAction with subtypes := [.attack] } }
  let nonAttack : TargetSpec :=
    { kind := .cardInZone .controller .graveyard, filter := { runebladeAction with excludeSubtypes := [.attack] } }
  let move (slot : Nat) := Effect.prim (.moveCard (.slot slot) .deck .top false)
  { Meta.ARC_079_meta with
    front := { Meta.ARC_079_meta.front with abilities :=
      [ .activated .action false { actionPoints := 1, resources := 1 } [{ cost := .destroySelf }]
        none false { targets := [attack, nonAttack], body := .seqL [move 0, move 1] } ] }
    status := .full }

/-- The static resource discount shared by Runechant-dependent cards. -/
def runechantPlayDiscount : Ability :=
  .static_ none .self_ (.modifyPlayCostPerRunechant (-1))

/-- Arknight Ascendancy (ARC080). -/
def ARC_080_R : CardDef :=
  { Meta.ARC_080_R_meta with
    front := { Meta.ARC_080_R_meta.front with abilities :=
      [ runechantPlayDiscount
      , .triggered .onHit false none none
          { body := .prim (.createTokenForAttackDamage .controller runechantToken.id) } ] }
    status := .full }

/-- Mordred Tide (ARC081). -/
def ARC_081_R : CardDef :=
  let body : Effect := .grant (.player .controller) (.addTokenCreation runechantToken.id 1) .thisTurn
  { Meta.ARC_081_R_meta with
    front := { Meta.ARC_081_R_meta.front with playEffect := some { body } }
    status := .full }

/-- Ninth Blade of the Blood Oath (ARC082). -/
def ARC_082_Y : CardDef :=
  { Meta.ARC_082_Y_meta with
    front := { Meta.ARC_082_Y_meta.front with abilities := [runechantPlayDiscount] }
    status := .full }

/-- Become the Arknight (ARC083). -/
def ARC_083_B : CardDef :=
  let action : CardFilter := { types := [.action] }
  let runeblade : CardFilter := { action with supertypes := [.class_ .runeblade] }
  let search (filter : CardFilter) :=
    Effect.prim (.searchDeck .controller filter (some 1) .hand true none false)
  let discard := Effect.discardChosen .controller action CardFilter.attackAction
    (search { runeblade with excludeSubtypes := [.attack] })
    (search { runeblade with subtypes := [.attack] })
  let body := Effect.seqL [.may discard .nop, .prim (.shuffleZone .controller .deck)]
  { Meta.ARC_083_B_meta with
    front := { Meta.ARC_083_B_meta.front with
      keywords := [.specialization "Viserai", .goAgain]
      playEffect := some { body } }
    status := .full }

/-- Tome of the Arknight (ARC084). -/
def ARC_084_B : CardDef :=
  let nonAttack : CardFilter := { types := [.action], excludeSubtypes := [.attack] }
  let body : Effect := .prim (.revealTopPairToHand .controller CardFilter.attackAction nonAttack)
  { Meta.ARC_084_B_meta with
    front := { Meta.ARC_084_B_meta.front with playEffect := some { body } }
    status := .full }

/-- Spellblade attacks create a fixed number of Runechants when the attack begins. -/
def spellbladeAttackWithRunechants (card : CardDef) (count : Nat) : CardDef :=
  { card with front := { card.front with abilities :=
    [.triggered .onAttack false none none
      { body := .prim (.createToken .controller runechantToken.id count) }] } }

/-- Spellblade Assault (ARC085). -/
def ARC_085_R : CardDef := { spellbladeAttackWithRunechants Meta.ARC_085_R_meta 2 with status := .full }

/-- Spellblade Assault (ARC086). -/
def ARC_086_Y : CardDef := { spellbladeAttackWithRunechants Meta.ARC_086_Y_meta 2 with status := .full }

/-- Spellblade Assault (ARC087). -/
def ARC_087_B : CardDef := { spellbladeAttackWithRunechants Meta.ARC_087_B_meta 2 with status := .full }

/-- Reduce to Runechant shares the Runechant cost discount across its pitch strips. -/
def reduceToRunechant (card : CardDef) : CardDef :=
  let body : Effect := .prim (.createToken .controller runechantToken.id 1)
  { card with
    front := { card.front with
      abilities := [runechantPlayDiscount]
      playEffect := some { body } } }

/-- Reduce to Runechant (ARC088). -/
def ARC_088_R : CardDef := { reduceToRunechant Meta.ARC_088_R_meta with status := .full }

/-- Reduce to Runechant (ARC089). -/
def ARC_089_Y : CardDef := { reduceToRunechant Meta.ARC_089_Y_meta with status := .full }

/-- Reduce to Runechant (ARC090). -/
def ARC_090_B : CardDef := { reduceToRunechant Meta.ARC_090_B_meta with status := .full }

/-- Oath of the Arknight applies to the next matching card or weapon attack this turn. -/
def oathOfTheArknight (card : CardDef) (bonus : Int) : CardDef :=
  let runeblade : CardFilter := { supertypes := [.class_ .runeblade] }
  let body := Effect.seqL
    [ .grant (.nextAttack runeblade) (.addPower (.const bonus)) .thisTurn
    , .prim (.createToken .controller runechantToken.id 1) ]
  { card with front := { card.front with playEffect := some { body } } }

/-- Oath of the Arknight (ARC091). -/
def ARC_091_R : CardDef := { oathOfTheArknight Meta.ARC_091_R_meta 3 with status := .full }

/-- Oath of the Arknight (ARC092). -/
def ARC_092_Y : CardDef := { oathOfTheArknight Meta.ARC_092_Y_meta 2 with status := .full }

/-- Oath of the Arknight (ARC093). -/
def ARC_093_B : CardDef := { oathOfTheArknight Meta.ARC_093_B_meta 1 with status := .full }

/-- An attack whose only ability is the shared Runechant resource discount. -/
def discountedRunebladeAttack (card : CardDef) : CardDef :=
  { card with front := { card.front with abilities := [runechantPlayDiscount] } }

/-- Amplify the Arknight (ARC094). -/
def ARC_094_R : CardDef := { discountedRunebladeAttack Meta.ARC_094_R_meta with status := .full }

/-- Amplify the Arknight (ARC095). -/
def ARC_095_Y : CardDef := { discountedRunebladeAttack Meta.ARC_095_Y_meta with status := .full }

/-- Amplify the Arknight (ARC096). -/
def ARC_096_B : CardDef := { discountedRunebladeAttack Meta.ARC_096_B_meta with status := .full }

/-- Drawn to the Dark Dimension combines the discount with a draw on attack. -/
def drawnToDarkDimension (card : CardDef) : CardDef :=
  { card with front := { card.front with abilities :=
    [ runechantPlayDiscount
    , .triggered .onAttack false none none { body := .prim (.draw .controller (.const 1)) } ] } }

/-- Drawn to the Dark Dimension (ARC097). -/
def ARC_097_R : CardDef := { drawnToDarkDimension Meta.ARC_097_R_meta with status := .full }

/-- Drawn to the Dark Dimension (ARC098). -/
def ARC_098_Y : CardDef := { drawnToDarkDimension Meta.ARC_098_Y_meta with status := .full }

/-- Drawn to the Dark Dimension (ARC099). -/
def ARC_099_B : CardDef := { drawnToDarkDimension Meta.ARC_099_B_meta with status := .full }

/-- Rune Flash (ARC100). -/
def ARC_100_R : CardDef := { discountedRunebladeAttack Meta.ARC_100_R_meta with status := .full }

/-- Rune Flash (ARC101). -/
def ARC_101_Y : CardDef := { discountedRunebladeAttack Meta.ARC_101_Y_meta with status := .full }

/-- Rune Flash (ARC102). -/
def ARC_102_B : CardDef := { discountedRunebladeAttack Meta.ARC_102_B_meta with status := .full }

/-- Spellblade Strike (ARC103). -/
def ARC_103_R : CardDef := { spellbladeAttackWithRunechants Meta.ARC_103_R_meta 1 with status := .full }

/-- Spellblade Strike (ARC104). -/
def ARC_104_Y : CardDef := { spellbladeAttackWithRunechants Meta.ARC_104_Y_meta 1 with status := .full }

/-- Spellblade Strike (ARC105). -/
def ARC_105_B : CardDef := { spellbladeAttackWithRunechants Meta.ARC_105_B_meta 1 with status := .full }

/-- Bloodspill Invocation watches attack-action hits and damage to its controlling hero. -/
def bloodspillInvocation (card : CardDef) (count : Nat) : CardDef :=
  let destroy := Effect.prim (.destroy .self_)
  let hit := Effect.seqL [destroy, .prim (.createToken .controller runechantToken.id count)]
  { card with front := { card.front with abilities :=
    [ .triggered .onAttackActionHit false none none { body := hit }
    , .triggered .onControllerDamaged false none none { body := destroy } ] } }

/-- Bloodspill Invocation (ARC106). -/
def ARC_106_R : CardDef := { bloodspillInvocation Meta.ARC_106_R_meta 3 with status := .full }

/-- Bloodspill Invocation (ARC107). -/
def ARC_107_Y : CardDef := { bloodspillInvocation Meta.ARC_107_Y_meta 2 with status := .full }

/-- Bloodspill Invocation (ARC108). -/
def ARC_108_B : CardDef := { bloodspillInvocation Meta.ARC_108_B_meta 1 with status := .full }

/-- Read the Runes creates a single batch with the count printed on each pitch strip. -/
def readTheRunes (card : CardDef) (count : Nat) : CardDef :=
  let body : Effect := .prim (.createToken .controller runechantToken.id count)
  { card with front := { card.front with playEffect := some { body } } }

/-- Read the Runes (ARC109). -/
def ARC_109_R : CardDef := { readTheRunes Meta.ARC_109_R_meta 3 with status := .full }

/-- Read the Runes (ARC110). -/
def ARC_110_Y : CardDef := { readTheRunes Meta.ARC_110_Y_meta 2 with status := .full }

/-- Read the Runes (ARC111). -/
def ARC_111_B : CardDef := { readTheRunes Meta.ARC_111_B_meta 1 with status := .full }

/-- Runechant (ARC112). -/
def ARC_112 : CardDef := { runechantToken with status := .full }

/-- Kano's instant activation grants a temporary permission for a single matching card. -/
def kanoHero (card : CardDef) : CardDef :=
  let nonAttack : CardFilter := { types := [.action], excludeSubtypes := [.attack] }
  let ability := Ability.activated .instant false { resources := 3 } [] none false
    { body := .prim (.lookTopToBanishedAsInstant .controller nonAttack) }
  { card with front := { card.front with abilities := [ability] } }

/-- Kano, Dracai of Aether (ARC113). -/
def ARC_113 : CardDef := { kanoHero Meta.ARC_113_meta with status := .full }

/-- Kano (ARC114). -/
def ARC_114 : CardDef := { kanoHero Meta.ARC_114_meta with status := .full }

/-- Crucible of Aetherweave (ARC115). -/
def ARC_115 : CardDef :=
  let body : Effect := .grant (.player .controller) (.addToNextArcaneCard (.const 1)) .thisTurn
  let ability := Ability.activated .instant true { resources := 1 } [] none false { body }
  { Meta.ARC_115_meta with
    front := { Meta.ARC_115_meta.front with abilities := [ability] }
    status := .full }

/-- Eligibility for effects that apply to Wizard non-attack action cards. -/
def wizardNonAttackAction : CardFilter :=
  { supertypes := [.class_ .wizard], types := [.action], excludeSubtypes := [.attack] }

/-- Storm Striders (ARC116). -/
def ARC_116 : CardDef :=
  let body : Effect := .grant (.player .controller) (.nextCardAsInstant wizardNonAttackAction) .thisTurn
  let ability := Ability.activated .instant false { resources := 1 } [{ cost := .destroySelf }]
    none false { body }
  { Meta.ARC_116_meta with
    front := { Meta.ARC_116_meta.front with abilities := [ability] }
    status := .full }

/-- Robe of Rapture (ARC117). -/
def ARC_117 : CardDef :=
  let body : Effect := .prim (.gainResource .controller (.const 3))
  let ability := Ability.activated .action false { actionPoints := 1 } [{ cost := .destroySelf }]
    none false { body }
  { Meta.ARC_117_meta with
    front := { Meta.ARC_117_meta.front with abilities := [ability] }
    status := .full }

/-- Blazing Aether (ARC118). -/
def ARC_118_R : CardDef :=
  let target : PlayerRef := .ownerOfSlot 0
  let effect : EffectDef :=
    { targets := [{ kind := .hero }]
      body := .prim (.dealDamage .arcane target (.arcaneDamageDealtTo target)) }
  { Meta.ARC_118_R_meta with
    front := { Meta.ARC_118_R_meta.front with playEffect := some effect }
    status := .full }

/-- Sonic Boom (ARC119). -/
def ARC_119_Y : CardDef :=
  let effect : EffectDef :=
    { targets := [{ kind := .opposingHero }]
      body := .seqL
        [ .prim (.dealDamage .arcane (.ownerOfSlot 0) (.const 3))
        , .prim (.lookTopToBanishedAsInstant .controller wizardNonAttackAction true) ] }
  { Meta.ARC_119_Y_meta with
    front := { Meta.ARC_119_Y_meta.front with playEffect := some effect }
    status := .full }

/-- Forked Lightning (ARC120). -/
def ARC_120_R : CardDef :=
  let effect : EffectDef :=
    { targets := [{ kind := .hero }, { kind := .hero }]
      body := .prim (.dealArcaneDamageToPair (.ownerOfSlot 0) (.ownerOfSlot 1) 2) }
  { Meta.ARC_120_R_meta with
    front := { Meta.ARC_120_R_meta.front with playEffect := some effect }
    status := .full }

/-- Lesson in Lava (ARC121). -/
def ARC_121_Y : CardDef :=
  let filter : CardFilter := { supertypes := [.class_ .wizard] }
  let search : Effect := .prim (.searchDeckToTop .controller filter (some .sourceArcaneDamage))
  let effect : EffectDef :=
    { targets := [{ kind := .opposingHero }]
      body := .seqL
        [ .prim (.dealDamage .arcane (.ownerOfSlot 0) (.const 3))
        , .ifThen .sourceDealtArcaneDamage (.may search .nop) .nop ] }
  { Meta.ARC_121_Y_meta with
    front := { Meta.ARC_121_Y_meta.front with playEffect := some effect }
    status := .full }

/-- Tome of Aetherwind (ARC122). Its two mode selections resolve in printed order (CR 1.7.5b). -/
def ARC_122_R : CardDef :=
  let modifyArcane : Effect := .grant (.player .controller) (.addToNextArcaneCard (.const 1)) .thisTurn
  let drawOne : Effect := .prim (.draw .controller (.const 1))
  let modes : List ModeSpec :=
    [ { body := .seqL [modifyArcane, modifyArcane] }
    , { body := .seqL [modifyArcane, drawOne] }
    , { body := .seqL [drawOne, drawOne] } ]
  { Meta.ARC_122_R_meta with
    front := { Meta.ARC_122_R_meta.front with playEffect := some { body := .nop, modes } }
    status := .full }

/-- The three Absorb in Aether printings share the same arcane replacement effect. -/
def absorbInAether (card : CardDef) : CardDef :=
  let effect : Effect := .grant (.player .controller) (.addToNextArcaneCard (.const 2)) .thisTurn
  { card with front := { card.front with playEffect := some { body := effect } } }

/-- Absorb in Aether (ARC123). -/
def ARC_123_R : CardDef := { absorbInAether Meta.ARC_123_R_meta with status := .full }

/-- Absorb in Aether (ARC124). -/
def ARC_124_Y : CardDef := { absorbInAether Meta.ARC_124_Y_meta with status := .full }

/-- Absorb in Aether (ARC125). -/
def ARC_125_B : CardDef := { absorbInAether Meta.ARC_125_B_meta with status := .full }

/-- Aether Spindle uses the damage actually dealt to determine the cards it can look at. -/
def aetherSpindle (card : CardDef) (damage : Int) : CardDef :=
  let effect : EffectDef :=
    { targets := [{ kind := .opposingHero }]
      body := .seqL
        [ .prim (.dealDamage .arcane (.ownerOfSlot 0) (.const damage))
        , .prim (.optValue .controller .sourceArcaneDamage) ] }
  { card with front := { card.front with playEffect := some effect } }

/-- Aether Spindle (ARC126). -/
def ARC_126_R : CardDef := { aetherSpindle Meta.ARC_126_R_meta 4 with status := .full }

/-- Aether Spindle (ARC127). -/
def ARC_127_Y : CardDef := { aetherSpindle Meta.ARC_127_Y_meta 3 with status := .full }

/-- Aether Spindle (ARC128). -/
def ARC_128_B : CardDef := { aetherSpindle Meta.ARC_128_B_meta 2 with status := .full }

/-- Stir the Aetherwinds applies timing and damage to the same next eligible card. -/
def stirTheAetherwinds (card : CardDef) (bonus : Nat) : CardDef :=
  let effect : Effect :=
    .grant (.player .controller) (.nextCardAsInstant wizardNonAttackAction bonus) .thisTurn
  { card with front := { card.front with playEffect := some { body := effect } } }

/-- Stir the Aetherwinds (ARC129). -/
def ARC_129_R : CardDef := { stirTheAetherwinds Meta.ARC_129_R_meta 3 with status := .full }

/-- Stir the Aetherwinds (ARC130). -/
def ARC_130_Y : CardDef := { stirTheAetherwinds Meta.ARC_130_Y_meta 2 with status := .full }

/-- Stir the Aetherwinds (ARC131). -/
def ARC_131_B : CardDef := { stirTheAetherwinds Meta.ARC_131_B_meta 1 with status := .full }

/-- Gain Go Again after a targeted arcane spell actually deals more damage than printed. -/
def surgeGoAgain (base : CardDef) (damage : Nat) : CardDef :=
  let hit := Effect.prim (.dealDamage .arcane (.ownerOfSlot 0) (.const (Int.ofNat damage)))
  let surge := Effect.grant .self_ (.grantKeyword .goAgain) .thisTurn
  let effect : EffectDef := {
    targets := [{ kind := .hero }]
    body := .seqL [hit, .ifThen (.sourceDealtArcaneAtLeast (damage + 1)) surge .nop] }
  { base with front := { base.front with playEffect := some effect } }

/-- Aether Flare uses the damage actually dealt to modify the next eligible card. -/
def aetherFlare (card : CardDef) (damage : Int) : CardDef :=
  let effect : EffectDef :=
    { targets := [{ kind := .opposingHero }]
      body := .seqL
        [ .prim (.dealDamage .arcane (.ownerOfSlot 0) (.const damage))
        , .grant (.player .controller) (.addToNextArcaneCard .sourceArcaneDamage) .thisTurn ] }
  { card with front := { card.front with playEffect := some effect } }

/-- Aether Flare (ARC132). -/
def ARC_132_R : CardDef := { aetherFlare Meta.ARC_132_R_meta 3 with status := .full }

/-- Aether Flare (ARC133). -/
def ARC_133_Y : CardDef := { aetherFlare Meta.ARC_133_Y_meta 2 with status := .full }

/-- Aether Flare (ARC134). -/
def ARC_134_B : CardDef := { aetherFlare Meta.ARC_134_B_meta 1 with status := .full }

/-- Index selects one viewed card for the top and orders the remaining viewed cards on the bottom. -/
def indexDeck (card : CardDef) (count : Nat) : CardDef :=
  let effect : Effect := .prim (.lookDeckToTopAndBottom .controller count)
  { card with front := { card.front with playEffect := some { body := effect } } }

/-- Index (ARC135). -/
def ARC_135_R : CardDef := { indexDeck Meta.ARC_135_R_meta 5 with status := .full }

/-- Index (ARC136). -/
def ARC_136_Y : CardDef := { indexDeck Meta.ARC_136_Y_meta 4 with status := .full }

/-- Index (ARC137). -/
def ARC_137_B : CardDef := { indexDeck Meta.ARC_137_B_meta 3 with status := .full }

/-- Reverberate permits an eligible hand card based on the actual damage dealt. -/
def reverberate (card : CardDef) (damage : Int) : CardDef :=
  let banish : Effect :=
    .prim (.banishHandToPlayAsInstant .controller wizardNonAttackAction .sourceArcaneDamage)
  let effect : EffectDef :=
    { targets := [{ kind := .opposingHero }]
      body := .seqL
        [ .prim (.dealDamage .arcane (.ownerOfSlot 0) (.const damage))
        , .ifThen .sourceDealtArcaneDamage banish .nop ] }
  { card with front := { card.front with playEffect := some effect } }

/-- Reverberate (ARC138). -/
def ARC_138_R : CardDef := { reverberate Meta.ARC_138_R_meta 3 with status := .full }

/-- Reverberate (ARC139). -/
def ARC_139_Y : CardDef := { reverberate Meta.ARC_139_Y_meta 2 with status := .full }

/-- Reverberate (ARC140). -/
def ARC_140_B : CardDef := { reverberate Meta.ARC_140_B_meta 1 with status := .full }

/-- Wizard actions that deal a fixed amount of arcane damage to any hero. -/
def arcaneAtHero (card : CardDef) (damage : Int) : CardDef :=
  let effect : EffectDef :=
    { targets := [{ kind := .hero }]
      body := .prim (.dealDamage .arcane (.ownerOfSlot 0) (.const damage)) }
  { card with front := { card.front with playEffect := some effect } }

/-- Scalding Rain (ARC141). -/
def ARC_141_R : CardDef := { arcaneAtHero Meta.ARC_141_R_meta 4 with status := .full }

/-- Scalding Rain (ARC142). -/
def ARC_142_Y : CardDef := { arcaneAtHero Meta.ARC_142_Y_meta 3 with status := .full }

/-- Scalding Rain (ARC143). -/
def ARC_143_B : CardDef := { arcaneAtHero Meta.ARC_143_B_meta 2 with status := .full }

/-- Zap (ARC144). -/
def ARC_144_R : CardDef := { arcaneAtHero Meta.ARC_144_R_meta 3 with status := .full }

/-- Zap (ARC145). -/
def ARC_145_Y : CardDef := { arcaneAtHero Meta.ARC_145_Y_meta 2 with status := .full }

/-- Zap (ARC146). -/
def ARC_146_B : CardDef := { arcaneAtHero Meta.ARC_146_B_meta 1 with status := .full }

/-- Voltic Bolt (ARC147). -/
def ARC_147_R : CardDef := { arcaneAtHero Meta.ARC_147_R_meta 5 with status := .full }

/-- Voltic Bolt (ARC148). -/
def ARC_148_Y : CardDef := { arcaneAtHero Meta.ARC_148_Y_meta 4 with status := .full }

/-- Voltic Bolt (ARC149). -/
def ARC_149_B : CardDef := { arcaneAtHero Meta.ARC_149_B_meta 3 with status := .full }

/-- Arcanite Skullcap (ARC150). Its extra defense and barrier depend on current life totals. -/
def ARC_150 : CardDef :=
  let condition := some Condition.lessLifeThanOpponent
  { Meta.ARC_150_meta with
    front :=
      { Meta.ARC_150_meta.front with
        keywords := [.battleworn]
        abilities :=
          [ .static_ condition .self_ (.addDefense (.const 1))
          , .static_ condition .self_ (.grantKeyword (.arcaneBarrier 3)) ] }
    status := .full }

/-- Talismanic Lens (ARC151). -/
def ARC_151 : CardDef :=
  let ability := Ability.activated .instant false {} [{ cost := .destroySelf }]
    none false { body := .prim (.opt .controller 2) }
  { Meta.ARC_151_meta with
    front := { Meta.ARC_151_meta.front with abilities := [ability] }
    status := .full }

/-- Vest of the First Fist (ARC152). -/
def ARC_152 : CardDef :=
  let reward : Effect :=
    .ifThen (.not_ .sourceInArena) (.prim (.gainResource .controller (.const 2))) .nop
  let body : Effect := .ifThen .sourceInArena (.may (.prim (.destroy .self_)) reward) .nop
  let ability := Ability.triggered .onAttackActionHit false none none { body }
  { Meta.ARC_152_meta with
    front := { Meta.ARC_152_meta.front with abilities := [ability] }
    status := .full }

/-- Bracers of Belief (ARC153). -/
def ARC_153 : CardDef :=
  let pitch : VarId := ⟨0⟩
  let bonus : Effect :=
    .grant (.nextCardPlayed CardFilter.attackAction) (.addPower (.subtractBound 3 pitch)) .thisTurn
  let body : Effect := .bindRevealTopPitch .controller pitch bonus
  let ability := Ability.activated .action false { actionPoints := 1 } [{ cost := .destroySelf }]
    none true { body }
  { Meta.ARC_153_meta with
    front := { Meta.ARC_153_meta.front with abilities := [ability] }
    status := .full }

/-- Mage Master Boots (ARC154). -/
def ARC_154 : CardDef :=
  let body : Effect := .grant (.player .controller) .nextNonAttackActionGoAgain .thisTurn
  let ability := Ability.activated .action false { actionPoints := 1, resources := 1 }
    [{ cost := .destroySelf }] none true { body }
  { Meta.ARC_154_meta with
    front := { Meta.ARC_154_meta.front with abilities := [ability] }
    status := .full }

/-- Nullrune Hood (ARC155). -/
def ARC_155 : CardDef := { Meta.ARC_155_meta with status := .full }

/-- Nullrune Robe (ARC156). -/
def ARC_156 : CardDef := { Meta.ARC_156_meta with status := .full }

/-- Nullrune Gloves (ARC157). -/
def ARC_157 : CardDef := { Meta.ARC_157_meta with status := .full }

/-- Nullrune Boots (ARC158). -/
def ARC_158 : CardDef := { Meta.ARC_158_meta with status := .full }

/-- Command and Conquer (ARC159). -/
def ARC_159_R : CardDef :=
  let base := Meta.ARC_159_R_meta
  let abilities : List Ability :=
    [.static_ none .self_ .forbidDefenseReactionsOnAttack,
     .triggered .onHitHero false none none { body := .prim (.destroyArsenal .defendingHero) }]
  { base with front := { base.front with abilities }, status := .full }

/-- Art of War (ARC160). Each play mode is one distinct pair in printed order (CR 1.7.5b). -/
def ARC_160_Y : CardDef :=
  let base := Meta.ARC_160_Y_meta
  let buff : Effect :=
    .seqL [.grant (.allMatching .controller .attackAction) (.addPower (.const 1)) .thisTurn,
      .grant (.allMatching .controller .attackAction) (.addDefense (.const 1)) .thisTurn]
  let goAgain : Effect :=
    .grant (.nextCardPlayed .attackAction) (.grantKeyword .goAgain) .thisTurn
  let defend : Effect := .grant (.player .controller) .allowAttackActionDefendFromArsenal .thisTurn
  let banish : Effect := .prim (.banishHandThenDraw .controller .attackAction 2)
  let pairs := [(buff, goAgain), (buff, defend), (buff, banish),
    (goAgain, defend), (goAgain, banish), (defend, banish)]
  let modes : List ModeSpec := pairs.map fun (first, second) => { body := .seqL [first, second] }
  { base with front := { base.front with playEffect := some { modes := modes } }, status := .full }

/-- Pursuit of Knowledge (ARC161). -/
def ARC_161_B : CardDef :=
  let base := Meta.ARC_161_B_meta
  let hit : Effect := .grant (.hero .controller) (.addIntellect 1) .thisTurn
  let ability := Ability.triggered .onHit false none none { body := hit }
  { base with front := { base.front with abilities := [ability] }, status := .full }

/-- Chains of Eminence (ARC162). -/
def ARC_162_R : CardDef :=
  let base := Meta.ARC_162_R_meta
  let abilities : List Ability :=
    [.triggered .onEnterArena false none none { body := .prim (.restrictNamedCard none) },
     .triggered .onStartOfActionPhase false none none { body := .prim (.destroy .self_) }]
  { base with front := { base.front with abilities }, status := .full }

/-- Rusted Relic (ARC163). -/
def ARC_163_B : CardDef := { Meta.ARC_163_B_meta with status := .full }

/-- Check the life comparison at play time and gain life on a hit. -/
def lifeForALife (base : CardDef) : CardDef :=
  let abilities : List Ability :=
    [.triggered .onPlay false none (some .lessLifeThanOpponent)
       { body := .grant .self_ (.grantKeyword .goAgain) .thisChainLink },
     .triggered .onHit false none none { body := .prim (.gainLife .controller (.const 1)) }]
  { base with front := { base.front with abilities } }

/-- Life for a Life Red (ARC164). -/
def ARC_164_R : CardDef := { lifeForALife Meta.ARC_164_R_meta with status := .full }

/-- Life for a Life Yellow (ARC165). -/
def ARC_165_Y : CardDef := { lifeForALife Meta.ARC_165_Y_meta with status := .full }

/-- Life for a Life Blue (ARC166). -/
def ARC_166_B : CardDef := { lifeForALife Meta.ARC_166_B_meta with status := .full }

/-- Install mandatory one-event damage prevention until the aura is destroyed. -/
def enchantingMelody (base : CardDef) (amount : Nat) : CardDef :=
  let abilities : List Ability :=
    [.static_ none .self_ (.destroySelfToPreventDamage amount),
     .triggered .onStartOfEndPhase false none (some (.not_ .nonAttackActionPlayedThisTurn))
       { body := .prim (.destroy .self_) }]
  { base with front := { base.front with abilities } }

/-- Enchanting Melody Red (ARC167). -/
def ARC_167_R : CardDef := { enchantingMelody Meta.ARC_167_R_meta 4 with status := .full }

/-- Enchanting Melody Yellow (ARC168). -/
def ARC_168_Y : CardDef := { enchantingMelody Meta.ARC_168_Y_meta 3 with status := .full }

/-- Enchanting Melody Blue (ARC169). -/
def ARC_169_B : CardDef := { enchantingMelody Meta.ARC_169_B_meta 2 with status := .full }

/-- Register a draw on the next attack action hit and a separate arsenal play bonus. -/
def plunderRun (base : CardDef) (bonus : Int) : CardDef :=
  let body : Effect := .seqL
    [.prim (.drawOnNextAttackActionHit 1),
     .ifThen .playedFromArsenal
       (.grant (.nextCardPlayed .attackAction) (.addPower (.const bonus)) .thisTurn) .nop]
  { base with front := { base.front with playEffect := some { body } } }

/-- Plunder Run Red (ARC170). -/
def ARC_170_R : CardDef := { plunderRun Meta.ARC_170_R_meta 3 with status := .full }

/-- Plunder Run Yellow (ARC171). -/
def ARC_171_Y : CardDef := { plunderRun Meta.ARC_171_Y_meta 2 with status := .full }

/-- Plunder Run Blue (ARC172). -/
def ARC_172_B : CardDef := { plunderRun Meta.ARC_172_B_meta 1 with status := .full }

/-- Reveal a pitch value, then create a turn-long shield restricted to arcane damage. -/
def eirinasPrayer (base : CardDef) (maximum : Int) : CardDef :=
  let body : Effect := .bindRevealTopPitch .controller ⟨0⟩
    (.prim (.preventNextDamage .controller (.subtractBound maximum ⟨0⟩) .thisTurn (some .arcane)))
    (some 0)
  { base with front := { base.front with playEffect := some { body } } }

/-- Eirina's Prayer Red (ARC173). -/
def ARC_173_R : CardDef := { eirinasPrayer Meta.ARC_173_R_meta 6 with status := .full }

/-- Eirina's Prayer Yellow (ARC174). -/
def ARC_174_Y : CardDef := { eirinasPrayer Meta.ARC_174_Y_meta 5 with status := .full }

/-- Eirina's Prayer Blue (ARC175). -/
def ARC_175_B : CardDef := { eirinasPrayer Meta.ARC_175_B_meta 4 with status := .full }

/-- Gain one action point on a public deck-to-zone move caused by a qualifying layer. -/
def backAlleyBreakline (base : CardDef) : CardDef :=
  let ability := Ability.triggered .onDeckMoveFaceUp false none none
    { body := .prim (.gainAP .controller (.const 1)) }
  { base with front := { base.front with abilities := [ability] } }

/-- Back Alley Breakline Red (ARC176). -/
def ARC_176_R : CardDef := { backAlleyBreakline Meta.ARC_176_R_meta with status := .full }

/-- Back Alley Breakline Yellow (ARC177). -/
def ARC_177_Y : CardDef := { backAlleyBreakline Meta.ARC_177_Y_meta with status := .full }

/-- Back Alley Breakline Blue (ARC178). -/
def ARC_178_B : CardDef := { backAlleyBreakline Meta.ARC_178_B_meta with status := .full }

/-- Offer a non-attack action card from the controller's graveyard after a hit. -/
def cadaverousContraband (base : CardDef) : CardDef :=
  let filter : CardFilter := { types := [.action], excludeSubtypes := [.attack] }
  let ability := Ability.triggered .onHit false none none
    { body := .prim (.putGraveyardCardOnDeck .controller filter) }
  { base with front := { base.front with abilities := [ability] } }

/-- Cadaverous Contraband Red (ARC179). -/
def ARC_179_R : CardDef := { cadaverousContraband Meta.ARC_179_R_meta with status := .full }

/-- Cadaverous Contraband Yellow (ARC180). -/
def ARC_180_Y : CardDef := { cadaverousContraband Meta.ARC_180_Y_meta with status := .full }

/-- Cadaverous Contraband Blue (ARC181). -/
def ARC_181_B : CardDef := { cadaverousContraband Meta.ARC_181_B_meta with status := .full }

/-- Opt two on a hit and have Go Again if played from arsenal. -/
def ferventForerunner (base : CardDef) : CardDef :=
  let abilities : List Ability :=
    [.triggered .onHit false none none { body := .prim (.opt .controller 2) },
     .static_ (some .playedFromArsenal) .self_ (.grantKeyword .goAgain)]
  { base with front := { base.front with abilities } }

/-- Fervent Forerunner Red (ARC182). -/
def ARC_182_R : CardDef := { ferventForerunner Meta.ARC_182_R_meta with status := .full }

/-- Fervent Forerunner Yellow (ARC183). -/
def ARC_183_Y : CardDef := { ferventForerunner Meta.ARC_183_Y_meta with status := .full }

/-- Fervent Forerunner Blue (ARC184). -/
def ARC_184_B : CardDef := { ferventForerunner Meta.ARC_184_B_meta with status := .full }

/-- Offer the hand-to-deck alternative and search for Sun Kiss on a hit. -/
def moonWish (base : CardDef) : CardDef :=
  let ability := Ability.triggered .onHit false none none
    { body := .prim (.searchDeck .controller { nameIn := ["Sun Kiss"] } (some 1) .hand true none) }
  let face := { base.front with
    playEffect := some { handCardInsteadOfResources := true }
    abilities := [ability] }
  { base with front := face }

/-- Moon Wish Red (ARC185). -/
def ARC_185_R : CardDef := { moonWish Meta.ARC_185_R_meta with status := .full }

/-- Moon Wish Yellow (ARC186). -/
def ARC_186_Y : CardDef := { moonWish Meta.ARC_186_Y_meta with status := .full }

/-- Moon Wish Blue (ARC187). -/
def ARC_187_B : CardDef := { moonWish Meta.ARC_187_B_meta with status := .full }

/-- Apply the power bonus while the preceding attack on this combat chain is a hit. -/
def pushThePoint (base : CardDef) : CardDef :=
  let face := { base.front with
    abilities := [.static_ (some .precedingAttackHit) .self_ (.addPower (.const 2))] }
  { base with front := face }

/-- Push the Point Red (ARC188). -/
def ARC_188_R : CardDef := { pushThePoint Meta.ARC_188_R_meta with status := .full }

/-- Push the Point Yellow (ARC189). -/
def ARC_189_Y : CardDef := { pushThePoint Meta.ARC_189_Y_meta with status := .full }

/-- Push the Point Blue (ARC190). -/
def ARC_190_B : CardDef := { pushThePoint Meta.ARC_190_B_meta with status := .full }

/-- Reveal the top card without moving it and apply its pitch as a power penalty. -/
def ravenousRabble (base : CardDef) : CardDef :=
  let pitch : VarId := ⟨0⟩
  let penalty : Effect := .grant .self_ (.addPower (.subtractBound 0 pitch)) .thisChainLink
  let ability := Ability.triggered .onAttack false none none
    { body := .bindRevealTopPitch .controller pitch penalty }
  { base with front := { base.front with abilities := [ability] } }

/-- Ravenous Rabble Red (ARC191). -/
def ARC_191_R : CardDef := { ravenousRabble Meta.ARC_191_R_meta with status := .full }

/-- Ravenous Rabble Yellow (ARC192). -/
def ARC_192_Y : CardDef := { ravenousRabble Meta.ARC_192_Y_meta with status := .full }

/-- Ravenous Rabble Blue (ARC193). -/
def ARC_193_B : CardDef := { ravenousRabble Meta.ARC_193_B_meta with status := .full }

/-- On a hit, grant instant timing for the next non-attack action card this turn. -/
def rifting (base : CardDef) : CardDef :=
  let nonAttack : CardFilter := { types := [.action], excludeSubtypes := [.attack] }
  let body : Effect := .grant (.player .controller) (.nextCardAsInstant nonAttack) .thisTurn
  let ability := Ability.triggered .onHit false none none { body }
  { base with front := { base.front with abilities := [ability] } }

/-- Rifting Red (ARC194). -/
def ARC_194_R : CardDef := { rifting Meta.ARC_194_R_meta with status := .full }

/-- Rifting Yellow (ARC195). -/
def ARC_195_Y : CardDef := { rifting Meta.ARC_195_Y_meta with status := .full }

/-- Rifting Blue (ARC196). -/
def ARC_196_B : CardDef := { rifting Meta.ARC_196_B_meta with status := .full }

/-- Use the controller's public action history to determine whether the attack has Go Again. -/
def vigorRush (base : CardDef) : CardDef :=
  let face := { base.front with
    abilities := [.static_ (some .nonAttackActionPlayedThisTurn) .self_ (.grantKeyword .goAgain)] }
  { base with front := face }

/-- Vigor Rush Red (ARC197). -/
def ARC_197_R : CardDef := { vigorRush Meta.ARC_197_R_meta with status := .full }

/-- Vigor Rush Yellow (ARC198). -/
def ARC_198_Y : CardDef := { vigorRush Meta.ARC_198_Y_meta with status := .full }

/-- Vigor Rush Blue (ARC199). -/
def ARC_199_B : CardDef := { vigorRush Meta.ARC_199_B_meta with status := .full }

/-- Opt 1 for the defending player when the defense reaction resolves. -/
def fateForeseen (base : CardDef) : CardDef :=
  let body : Effect := .prim (.opt .controller 1)
  { base with front := { base.front with playEffect := some { body } } }

/-- Fate Foreseen Red (ARC200). -/
def ARC_200_R : CardDef := { fateForeseen Meta.ARC_200_R_meta with status := .full }

/-- Fate Foreseen Yellow (ARC201). -/
def ARC_201_Y : CardDef := { fateForeseen Meta.ARC_201_Y_meta with status := .full }

/-- Fate Foreseen Blue (ARC202). -/
def ARC_202_B : CardDef := { fateForeseen Meta.ARC_202_B_meta with status := .full }

/-- Grant a power bonus to the next attack action card played this turn. -/
def nextAttackActionPower (bonus : Int) : Effect :=
  .grant (.nextCardPlayed .attackAction) (.addPower (.const bonus)) .thisTurn

/-- Increase the power of the next attack action card played this turn. -/
def comeToFight (base : CardDef) (bonus : Int) : CardDef :=
  let body := nextAttackActionPower bonus
  { base with front := { base.front with playEffect := some { body } } }

/-- Come to Fight Red (ARC203). -/
def ARC_203_R : CardDef := { comeToFight Meta.ARC_203_R_meta 3 with status := .full }

/-- Come to Fight Yellow (ARC204). -/
def ARC_204_Y : CardDef := { comeToFight Meta.ARC_204_Y_meta 2 with status := .full }

/-- Come to Fight Blue (ARC205). -/
def ARC_205_B : CardDef := { comeToFight Meta.ARC_205_B_meta 1 with status := .full }

/-- Buff the next attack action card and Opt 2 when played from arsenal. -/
def forceSight (base : CardDef) (bonus : Int) : CardDef :=
  let body := Effect.seqL [nextAttackActionPower bonus,
    .ifThen .playedFromArsenal (.prim (.opt .controller 2)) .nop]
  { base with front := { base.front with playEffect := some { body } } }

/-- Force Sight Red (ARC206). -/
def ARC_206_R : CardDef := { forceSight Meta.ARC_206_R_meta 3 with status := .full }

/-- Force Sight Yellow (ARC207). -/
def ARC_207_Y : CardDef := { forceSight Meta.ARC_207_Y_meta 2 with status := .full }

/-- Force Sight Blue (ARC208). -/
def ARC_208_B : CardDef := { forceSight Meta.ARC_208_B_meta 1 with status := .full }

/-- Register a single action-point trigger for the controller's qualifying action card. -/
def leadTheCharge (base : CardDef) (minCost : Nat) : CardDef :=
  let body : Effect := .onNextActionCardThisTurn minCost (.prim (.gainAP .controller (.const 1)))
  { base with front := { base.front with playEffect := some { body } } }

/-- Lead the Charge Red (ARC209). -/
def ARC_209_R : CardDef := { leadTheCharge Meta.ARC_209_R_meta 0 with status := .full }

/-- Lead the Charge Yellow (ARC210). -/
def ARC_210_Y : CardDef := { leadTheCharge Meta.ARC_210_Y_meta 1 with status := .full }

/-- Lead the Charge Blue (ARC211). -/
def ARC_211_B : CardDef := { leadTheCharge Meta.ARC_211_B_meta 2 with status := .full }

/-- Gain life, then draw and gain Go Again if the controller played Moon Wish this turn. -/
def sunKiss (base : CardDef) (life : Int) : CardDef :=
  let reward := Effect.seqL [.prim (.draw .controller (.const 1)),
    .grant .self_ (.grantKeyword .goAgain) .thisTurn]
  let body := Effect.seqL [.prim (.gainLife .controller (.const life)),
    .ifThen (.cardNamedPlayedThisTurn "Moon Wish") reward .nop]
  { base with front := { base.front with playEffect := some { body } } }

/-- Sun Kiss Red (ARC212). -/
def ARC_212_R : CardDef := { sunKiss Meta.ARC_212_R_meta 3 with status := .full }

/-- Sun Kiss Yellow (ARC213). -/
def ARC_213_Y : CardDef := { sunKiss Meta.ARC_213_Y_meta 2 with status := .full }

/-- Sun Kiss Blue (ARC214). -/
def ARC_214_B : CardDef := { sunKiss Meta.ARC_214_B_meta 1 with status := .full }

/-- Resolve the printing's Opt instruction before its printed Go Again. -/
def whisperOfTheOracle (base : CardDef) (count : Nat) : CardDef :=
  let body : Effect := .prim (.opt .controller count)
  { base with front := { base.front with playEffect := some { body } } }

/-- Whisper of the Oracle Red (ARC215). -/
def ARC_215_R : CardDef := { whisperOfTheOracle Meta.ARC_215_R_meta 4 with status := .full }

/-- Whisper of the Oracle Yellow (ARC216). -/
def ARC_216_Y : CardDef := { whisperOfTheOracle Meta.ARC_216_Y_meta 3 with status := .full }

/-- Whisper of the Oracle Blue (ARC217). -/
def ARC_217_B : CardDef := { whisperOfTheOracle Meta.ARC_217_B_meta 2 with status := .full }

/-- Verified logical cards first printed in the Arcane Rising booster. -/
def arcCards : List CardDef :=
  [ARC_000_B, ARC_001, ARC_002, ARC_003, ARC_004, ARC_005, ARC_006_R, ARC_007_B,
   ARC_008_R, ARC_009_Y, ARC_010_R, ARC_011_R, ARC_012_Y, ARC_013_B, ARC_014_R, ARC_015_Y,
   ARC_016_B, ARC_017_Y, ARC_018_B, ARC_019_R, ARC_020_R, ARC_021_Y, ARC_022_B,
   ARC_023_R, ARC_024_Y, ARC_025_B,
   ARC_026_R, ARC_027_Y, ARC_028_B,
   ARC_029_R, ARC_030_Y, ARC_031_B,
   ARC_032_R, ARC_033_Y, ARC_034_B, ARC_035_Y, ARC_036_R, ARC_037_B, ARC_038, ARC_039, ARC_040, ARC_041, ARC_042, ARC_043_R, ARC_044_R, ARC_045_R, ARC_046_B, ARC_047_Y, ARC_048_R, ARC_049_Y, ARC_050_B, ARC_051_R, ARC_052_Y, ARC_053_B, ARC_054_R, ARC_055_Y, ARC_056_B, ARC_057_R, ARC_058_Y, ARC_059_B, ARC_060_R, ARC_061_Y, ARC_062_B, ARC_063_R, ARC_064_Y, ARC_065_B, ARC_066_R, ARC_067_Y, ARC_068_B, ARC_069_R, ARC_070_Y, ARC_071_B, ARC_072_R, ARC_073_Y, ARC_074_B, ARC_075, ARC_076, ARC_077, ARC_078, ARC_079, ARC_080_R, ARC_081_R,
   ARC_082_Y, ARC_083_B, ARC_084_B, ARC_085_R, ARC_086_Y, ARC_087_B, ARC_088_R, ARC_089_Y, ARC_090_B,
   ARC_091_R, ARC_092_Y, ARC_093_B,
   ARC_094_R, ARC_095_Y, ARC_096_B,
   ARC_097_R, ARC_098_Y, ARC_099_B,
   ARC_100_R, ARC_101_Y, ARC_102_B,
   ARC_103_R, ARC_104_Y, ARC_105_B,
   ARC_106_R, ARC_107_Y, ARC_108_B,
   ARC_109_R, ARC_110_Y, ARC_111_B,
   ARC_112, ARC_113, ARC_114, ARC_115, ARC_116, ARC_117,
   ARC_118_R, ARC_119_Y, ARC_120_R, ARC_121_Y, ARC_122_R,
   ARC_123_R, ARC_124_Y, ARC_125_B,
   ARC_126_R, ARC_127_Y, ARC_128_B,
   ARC_129_R, ARC_130_Y, ARC_131_B,
   ARC_132_R, ARC_133_Y, ARC_134_B,
   ARC_135_R, ARC_136_Y, ARC_137_B,
   ARC_138_R, ARC_139_Y, ARC_140_B,
   ARC_141_R, ARC_142_Y, ARC_143_B,
   ARC_144_R, ARC_145_Y, ARC_146_B,
   ARC_147_R, ARC_148_Y, ARC_149_B,
   ARC_150, ARC_151, ARC_152, ARC_153, ARC_154, ARC_155, ARC_156, ARC_157, ARC_158, ARC_159_R,
   ARC_160_Y, ARC_161_B, ARC_162_R, ARC_163_B, ARC_164_R, ARC_165_Y, ARC_166_B, ARC_167_R,
   ARC_168_Y, ARC_169_B, ARC_170_R, ARC_171_Y, ARC_172_B, ARC_173_R,
   ARC_174_Y, ARC_175_B, ARC_176_R, ARC_177_Y, ARC_178_B, ARC_179_R, ARC_180_Y, ARC_181_B,
   ARC_182_R, ARC_183_Y, ARC_184_B, ARC_185_R, ARC_186_Y, ARC_187_B, ARC_188_R, ARC_189_Y, ARC_190_B,
   ARC_191_R, ARC_192_Y, ARC_193_B, ARC_194_R, ARC_195_Y, ARC_196_B, ARC_197_R, ARC_198_Y, ARC_199_B,
   ARC_200_R, ARC_201_Y, ARC_202_B, ARC_203_R, ARC_204_Y, ARC_205_B, ARC_206_R, ARC_207_Y, ARC_208_B,
   ARC_209_R, ARC_210_Y, ARC_211_B, ARC_212_R, ARC_213_Y, ARC_214_B, ARC_215_R, ARC_216_Y, ARC_217_B]

end FabCards.ARC

end

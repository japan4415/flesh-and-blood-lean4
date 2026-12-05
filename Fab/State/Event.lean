module

public import Fab.State.Zone
public import Fab.Core.Property
public import Fab.Card.IR.Filter

/-!
# Events and 4-stage replacement classification

Events emitted by board-modifying primitives and the four replacement-effect precedence stages
defined in the Comprehensive Rules (CR 1.9, 6.4-6.5).
-/

@[expose] public section

namespace Fab

/-- Observable game events proposed and emitted through `perform` (CR 1.9). -/
inductive Event where
  /-- An object moved from `src` to `dst` (`newId` differs from `oldId` iff `Zone.crosses`). -/
  | moved (oldId newId : ObjId) (src dst : Zone)
  /-- A destroy instruction succeeded on this object, identified before it left its zone (CR 8.5.4). -/
  | destroyed (source : ObjId)
  /-- An Ally died by being banished face-down while its damage was prevented. -/
  | allyDiedInBanishment (source : ObjId)
  /-- Phantasm destroyed an attack action card controlled by this hero. -/
  | attackActionDestroyedByPhantasm (controller : PlayerId) (source : ObjId)
  /-- An Illusionist attack, including an attacking permanent, was actually destroyed by Phantasm. -/
  | illusionistAttackDestroyedByPhantasm (controller : PlayerId) (source : ObjId)
  /-- A public permanent changed controller without leaving the arena (CR 8.5.35). -/
  | changedControl (id : ObjId) (previous next : PlayerId)
  /-- An equipment card has changed its equipped zone while remaining on the combat chain. -/
  | equippedOnChain (id : ObjId) (player : PlayerId)
  /-- An effect produced a new card in the specified destination (CR 8.5.40). -/
  | cardCreated (creator owner : PlayerId) (object : ObjId) (card : CardId) (zone : Zone)
  /-- Player `player` drew object `obj` from deck to hand (CR 4.1.6, 4.4.3f). -/
  | drawn (player : PlayerId) (obj : ObjId)
  /-- A private card's identity became public through a reveal effect (CR 8.5.17). -/
  | revealed (player : PlayerId) (obj : ObjId) (card : CardId)
  /-- A player publicly declared a card name (CR 8.5.21). -/
  | namedCard (player : PlayerId) (name : String)
  /-- A previously secret number was made public by the resolving effect. -/
  | revealedNumber (player : PlayerId) (number : Nat)
  /-- The player's existing hero became a demi-hero with a different face. -/
  | becameDemiHero (player : PlayerId) (hero : ObjId) (card : CardId)
  /-- Contents of a revealed outside-game booster. This is informational (CR 1.9.1a). -/
  | boosterOpened (player : PlayerId) (cards : List CardId)
  /-- Public counts of the cards put on the top and bottom by Opt (CR 8.5.22). -/
  | opted (player : PlayerId) (top bottom : Nat)
  /-- A player paid a boost cost, regardless of the class of the banished card (CR 8.3.9). -/
  | boosted (player : PlayerId)
  /-- A player paid a Beat Chest cost by discarding a card with enough power (CR 8.3.33). -/
  | beatChest (player : PlayerId)
  /-- A player gained control of an opponent's Gold token. -/
  | stoleGold (player : PlayerId)
  /-- Final result of a roll, after rerolls and ignores (CR 8.5.18, 8.5.33). -/
  | dieRolled (player : PlayerId) (result : Nat)
  /-- The crowd gave this hero the indicated response (CR 8.5.57). -/
  | crowdResponded (player : PlayerId) (response : CrowdResponse)
  /-- An arena object lost its last counter of this kind (CR 6.6.5c). -/
  | countersEmptied (source : ObjId) (kind : CounterKind)
  /-- A player successfully transcended a card (CR 8.5.54). -/
  | transcended (player : PlayerId)
  /-- A private card became public through a zone move or turning it face up (CR 3.0.8). -/
  | madePublic (player : PlayerId) (obj : ObjId) (card : CardId)
  /-- Player `player` pitched object `obj` generating `resources` `{r}` and `chi` `{c}` (CR 1.14.3). -/
  | pitched (player : PlayerId) (obj : ObjId) (resources chi : Nat)
  /-- Player `player` discarded object `obj` from hand, including a replaced destination (CR 8.5.5c). -/
  | discarded (player : PlayerId) (obj : ObjId)
  /-- The rules instruction that caused this discard selected the card at random. -/
  | discardedAtRandom (player : PlayerId) (obj : ObjId)
  /-- A card was charged to the hero's soul, creating the indicated new object (CR 8.5.29). -/
  | charged (player : PlayerId) (obj : ObjId)
  /-- An object was banished to its owner's zone, with the performing player when known (CR 8.5.1). -/
  | banished (owner : PlayerId) (obj : ObjId) (faceDown : Bool) (banisher : Option PlayerId := none)
  /-- A card was actually banished to pay a Scrap cost (CR 8.3.32). -/
  | scrapped (player : PlayerId) (card : ObjId)
  /-- The given layer declared a hero as a target (CR 6.6.6a). -/
  | targetedHero (layer : ObjId) (target : PlayerId)
  /-- The given layer declared an attack as a target (CR 5.1.4a). -/
  | targetedAttack (layer target : ObjId)
  /-- The given layer declared a weapon permanent as a target (CR 5.1.4a). -/
  | targetedWeapon (layer target : ObjId)
  /-- The given activated layer declared a defending card as a target (CR 5.2.2b). -/
  | targetedDefendingCard (layer target : ObjId)
  /-- The layer declared a target card on the combat chain or stack. -/
  | targetedCombatCard (layer target : ObjId)
  /-- The given layer declared an equipment as a target (CR 5.1.4a, 6.6.6a). -/
  | targetedEquipment (layer target : ObjId)
  /-- A triggered layer declared an aura permanent as a target (CR 6.6.6a). -/
  | targetedAura (layer target : ObjId)
  /-- The given card-layer declared a permanent as a target (CR 5.1.4a). -/
  | targetedPermanent (layer target : ObjId)
  /-- The given triggered layer declared a graveyard card as a target (CR 6.6.6a). -/
  | targetedGraveyardCard (layer target : ObjId)
  /-- A layer declared a face-up arsenal card as a target (CR 5.1.4a). -/
  | targetedArsenalCard (layer target : ObjId)
  /-- `amount` damage of kind `kind` (physical or arcane) was dealt to `target`. -/
  | damageDealt (target : PlayerId) (kind : DamageKind) (amount : Nat)
  /-- An opposing hero's positive life total reached zero after damage was committed. -/
  | heroDealtLethalDamage (source target : PlayerId)
  /-- A replacement effect on this source prevented a positive amount of arcane damage. -/
  | arcaneDamagePrevented (source : ObjId) (amount : Nat)
  /-- Independent hit event produced by an effect for a hero on this attack's active link. -/
  | heroHitOnLink (attacker target : PlayerId) (attack : ObjId)
  /-- A flicked dagger dealt damage and hit a hero independently of the current attack. -/
  | flickedDaggerHit (controller target : PlayerId) (dagger : ObjId) (dealt : Nat := 1)
  /-- Player `player` gained `amount` life. -/
  | lifeGained (player : PlayerId) (amount : Nat)
  /-- Player `player` lost `amount` life. -/
  | lifeLost (player : PlayerId) (amount : Nat)
  /-- The preceding life loss was dealt by a resolving Blood Debt ability. -/
  | bloodDebtLifeLost (player : PlayerId)
  /-- An effect reduced a non-hero living card's life. -/
  | livingCardLostLife (card : ObjId) (amount : Nat)
  /-- The given layer declared a public living card as a target (CR 5.1.4a). -/
  | targetedLivingCard (layer target : ObjId)
  /-- A non-hero living card was dealt damage (CR 8.5.3). -/
  | damageDealtToLivingCard (target : ObjId) (kind : DamageKind) (amount : Nat)
  /-- The player sharpened the indicated public arena object (CR 8.5.58a). -/
  | sharpened (player : PlayerId) (target : ObjId)
  /-- A Cure effect destroyed a Disease previously controlled by the affected player. -/
  | cured (affected : PlayerId) (disease : ObjId)
  /-- A player established a wager on the identified attack (CR 8.5.46a). -/
  | wagered (player : PlayerId) (attack : ObjId)
  /-- The player won the wager upon resolution of its trigger (CR 8.5.46a). -/
  | wagerWon (winner : PlayerId) (attack : ObjId)
  /-- The attacking object won its first wager for its controller. -/
  | attackWonFirstWager (controller : PlayerId) (attack : ObjId)
  /-- The indicated permanent changed from untapped to tapped (CR 8.5.55). -/
  | tapped (player : PlayerId) (permanent : ObjId)
  /-- The indicated permanent changed from tapped to untapped (CR 8.5.56). -/
  | untapped (player : PlayerId) (permanent : ObjId)
  /-- A token was actually created under the indicated player's control (CR 8.5.2). -/
  | tokenCreated (creator recipient : PlayerId) (token : CardId)
  /-- A token copy entered the arena with a known object identity. -/
  | tokenCopyEnteredArena (card : ObjId)
  /-- A token became a sub-card of a newly created permanent (CR 8.5.36). -/
  | transformedToken (prior permanent : ObjId)
  /-- An existing card transformed into the permanent under which it was put (CR 8.5.36). -/
  | transformedCard (prior permanent : ObjId)
  /-- A Figment was awakened in place by this player. -/
  | awakened (player : PlayerId) (figment : ObjId)
  /-- A clash took place, with its winner if there was a unique greatest power (CR 8.5.45). -/
  | clashed (first second : PlayerId) (winner : Option PlayerId)
  /-- The public card whose reveal earned this hero a unique clash win (CR 8.5.45a). -/
  | clashWonWith (winner opponent : PlayerId) (card : ObjId)
  /-- The Fragment triggered layer resolved, with the original defending hero (CR 8.3.43a). -/
  | fragmented (attack : ObjId) (attacker defender : PlayerId)
  /-- A player removed a steam counter using the token's Crank as it entered (CR 8.3.29a). -/
  | cranked (player : PlayerId) (token : ObjId)
  /-- The announced card paid Usurp by destroying this controlled Runechant. -/
  | usurped (player : PlayerId) (layer rune : ObjId)
  /-- A layer declared a face-up action card in banishment as its target. -/
  | targetedBanishedAction (layer target : ObjId)
  /-- A layer declared a face-up banished card as its target. -/
  | targetedBanishedCard (layer target : ObjId)
deriving DecidableEq, Repr

end Fab

end

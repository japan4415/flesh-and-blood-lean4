module

public import Fab.Core.Supertype

/-!
# Keywords

Ability and meta-static keywords printed on cards (CR 8.1-8.3).
Includes all WTR keywords and core FaB keywords for forward compatibility.
-/

@[expose] public section

namespace Fab

/-- A keyword instance printed on or granted to an object (CR 8.3). -/
inductive KeywordInst where
  /-- Action / attack grants +1 AP on resolution or Resolution Step (CR 8.3.5). -/
  | goAgain
  /-- Defending hero cannot defend with more than one card from hand (CR 8.3.4). -/
  | dominate
  /-- Defending hero cannot defend with more than one action card (CR 8.3.26). -/
  | overpower
  /-- Equipment gets a `-1{d}` counter on combat chain close if it defended (CR 8.3.2). -/
  | battleworn
  /-- Equipment is destroyed on combat chain close if it defended (CR 8.3.3). -/
  | bladeBreak
  /-- Equipment gets `-1{d}` on close if it defended and is destroyed at 0 or less (CR 8.3.10). -/
  | temper
  /-- Equipment gets `-1{d}` counters equal to its `{d}` on close if it defended (CR 8.3.36). -/
  | guardwell
  /-- Attack checks whether a named card was the previous link on the chain (CR 8.3.6). -/
  | combo
  /-- Attack triggers when dealing 4 or more damage to a hero (CR 8.3.7). -/
  | crush
  /-- Attack reaction / effect checks whether defender defended from hand (CR 8.3.8). -/
  | reprise
  /-- At most 1 copy by card name in a constructed card-pool (CR 8.3.15). -/
  | legendary
  /-- Card may only be included in a card-pool whose hero matches `heroName` (CR 8.3.16). -/
  | specialization (heroName : String)
  /-- Exempt from standard copy limits in deck construction. -/
  | unlimited
  /-- Card may be included in any hero's card-pool regardless of supertypes. -/
  | universal
  /-- Prevent up to `n` arcane damage by paying `{r}` equal to `n` (CR 8.3.1). -/
  | arcaneBarrier (n : Nat)
  /-- Arcane Barrier whose amount is determined by the source’s abilities. -/
  | arcaneBarrierVariable
  /-- A printed prevention ability for damage from a Shadow hero. -/
  | shadowResist (n : Nat)
  /-- Turns a card face-down after it moves from the arena to its owner’s graveyard. -/
  | wateryGrave
  /-- Allows a companion to be equipped alongside a two-handed weapon. -/
  | perched
  /-- Labels an ability based on the blue cards in the controller’s pitch zone. -/
  | highTide
  /-- Labels the effect generated when the crowd cheers. -/
  | crowdCheers
  /-- Labels the effect generated when the crowd boos. -/
  | crowdBoos
  /-- Places two countdown counters on a permanent. -/
  | suspense
  /-- Labels an ability dependent on pitching an Ice card. -/
  | iceBond
  /-- Labels an ability dependent on pitching a Lightning card. -/
  | lightningBond
  /-- Labels the power penalty when a card with sufficient defense defends. -/
  | fragment
  /-- Labels a Quickstrike ability. -/
  | quickstrike
  /-- Labels a Starfall ability. -/
  | starfall
  /-- Marks a printed ability to bind this permanent to another object. -/
  | binds
  /-- Marks the printed Usurp ability. -/
  | usurp
  /-- Adds a -1 life counter at the start of the controller’s end phase (CR 8.3.45). -/
  | decay
  /-- Starts outside the deck and leaves the game when it would die (CR 8.3.46). -/
  | incarnate
  /-- Marks a Unique permanent. -/
  | unique
  /-- Prevent up to `n` arcane damage by destroying this object (CR 8.3.11). -/
  | spellvoid (n : Nat)
  /-- Spellvoid X, with X equal to controlled equipment matching these name words. -/
  | spellvoidByEquipmentName (words : String)
  /-- Prevent up to `n` damage by paying `{r}` equal to `n` and destroying at end of chain (CR 8.3.19). -/
  | quell (n : Nat)
  /-- Mandatory replacement: destroy this to prevent `n` damage to your hero (CR 8.3.21). -/
  | ward (n : Nat)
  /-- Destroy attack and close chain if defended by non-Illusionist 6+ power attack action (CR 8.3.13). -/
  | phantasm
  /-- Permanent can be attacked; when targeted by an attack, destroy it and close chain (CR 8.3.14). -/
  | spectra
  /-- Lose 1 life at beginning of end phase while face-up in banished zone (CR 8.3.12). -/
  | bloodDebt
  /-- Optional banish top of deck for go again (CR 8.3.9). -/
  | boost
  /-- Stealth label keyword (CR 8.3.24). -/
  | stealth
  /-- Additional supertypes a player may use when building this hero's deck (CR 8.3.16). -/
  | essence (supertypes : List Supertype)
  /-- Optional reveal cost with an all-or-any supertype requirement (CR 8.3.17). -/
  | fusion (supertypes : List Supertype) (requiresAll : Bool)
  /-- End-phase flow cost for this supertype (CR 8.3). -/
  | channel (supertype : Supertype)
  /-- The printed resource cost of a Heave end-phase action (CR 8.3). -/
  | heave (resources : Nat)
  /-- Abilities inherited while this card is a material under another object. -/
  | material
  /-- A printed ability that can depend on being chain link four or higher. -/
  | rupture
  /-- Marks a printed Contract ability. -/
  | contract
  /-- Marks an ability that considers arcane damage exceeding a threshold. -/
  | surge
  /-- Flip to back face and put into owner's hand (CR 8.3). -/
  | transcend
  /-- Split card may be played for both halves via alternative cost (CR 8.3.38). -/
  | meld
  /-- Equipment may be equipped on top of a Base equipment. -/
  | evo
  /-- Equipment may be placed in any equipment slot. -/
  | modular
  /-- Equipment starts the game face-down in the arena. -/
  | cloaked
  /-- Attack gains +`n` power if defended by equipment. -/
  | piercing (n : Nat)
  /-- Card may be played / defended from banished or arsenal under ambush rules. -/
  | ambush
  /-- Card ceases to exist if it would be put into a graveyard or deck. -/
  | ephemeral
  /-- Labels an ability triggered by the source being charged to a hero's soul (CR 8.4.9). -/
  | solflare
  /-- Labels a defense trigger involving another card from hand (CR 8.4.10). -/
  | unity
  /-- Permits play from banished without the resource cost if enough Runechants are controlled (CR 8.3.27). -/
  | runeGate
  /-- Labels the destruction trigger when defending an eligible non-Illusionist attack (CR 8.3.25). -/
  | mirage
  /-- Labels an ability depending on equipped Evo cards (CR 8.4.11). -/
  | evoUpgrade
  /-- May remove an entry steam counter to gain an action point (CR 8.3.29). -/
  | crank
  /-- Optional additional cost of banishing item or equipment from graveyard (CR 8.3.32). -/
  | scrap
  /-- Labels a defense modifier that can destroy a controlled item (CR 8.4.12). -/
  | galvanize
  /-- Allows defending another hero (CR 8.3.31). -/
  | protect
  /-- Labels a continuous effect dependent on power of thirteen or more (CR 8.4.13). -/
  | tower
  /-- Ward whose amount is printed as a variable. -/
  | wardVariable
  /-- Optional additional cost of discarding a card with at least six power (CR 8.3.33). -/
  | beatChest
  /-- Heavy: gains +2{p} while it is the only card equipped to its controller's weapon zones. -/
  | heavy
  /-- Pairs: the weapon may be equipped alongside an off-hand. -/
  | pairs
  /-- Marks a conditional ability based on an Earth card pitched to pay for this card. -/
  | earthBond
  /-- Marks a conditional ability based on playing a Lightning card. -/
  | lightningFlow
  /-- Marks an ability requiring cards to be banished from the graveyard (CR 8.4.14). -/
  | decompose
  /-- Destroy the source to prevent an amount of arcane damage (CR 8.3.37). -/
  | arcaneShelter (amount : Nat)
  /-- Spellvoid whose amount is printed as a variable. -/
  | spellvoidVariable
deriving DecidableEq, Repr, Hashable

end Fab

end

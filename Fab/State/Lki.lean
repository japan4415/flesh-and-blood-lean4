module

public import Fab.Card.CardDef

/-!
# Last Known Information (LKI)

Immutable snapshot of an object's properties immediately before it leaves a zone or ceases to
exist (CR 1.2.3). Used when a chain link persists after its attacking card leaves the combat
chain (CR 3.5.4b) or when a previous weapon attack-proxy ceases to exist (CR 1.4.3).
-/

@[expose] public section

namespace Fab

/-- Immutable Last Known Information snapshot of an object (CR 1.2.3). -/
structure LkiSnapshot where
  /-- Logical card identifier, if derived from a card or token. -/
  cardId : Option CardId
  /-- Effective card name at the moment of the snapshot. -/
  name : String
  /-- Names available to rules if the object has multiple names. -/
  names : List String := []
  /-- Owner of the object. -/
  owner : PlayerId
  /-- Controller of the object at the moment of the snapshot. -/
  controller : PlayerId
  /-- Effective functional card types. -/
  types : List CardType := []
  /-- Effective subtypes. -/
  subtypes : List Subtype := []
  /-- Effective supertypes. -/
  supertypes : List Supertype := []
  /-- Color of the card at its last known location, if any (CR 2.0). -/
  color : Option ColorStrip := none
  /-- Colors independently gained by the object at its last known location. -/
  extraColors : List ColorStrip := []
  /-- Effective power `{p}`, if any. -/
  power : Option Int := none
  /-- Effective defense `{d}`, if any. -/
  defense : Option Int := none
  /-- Effective keywords, such as Go Again checked at Resolution Step (CR 7.6.2). -/
  keywords : List KeywordInst := []
  /-- Number of `-1{d}` counters on the object. -/
  minusDefenseCounters : Nat := 0
  /-- Number of `+1{p}` counters on the object. -/
  plusPowerCounters : Nat := 0
  /-- Named counters on the source just before it changed zones. -/
  extraCounters : List (String × Nat) := []
deriving DecidableEq, Repr

/-- Read a counter count from the fields shared by a live object and its snapshot. -/
def readCounterCount (minusDef plusPow : Nat) (extra : List (String × Nat)) : CounterKind → Nat
  | .minusOneDefense => minusDef
  | .plusOneDefense => (extra.find? (·.1 == "plus-one-defense")).map (·.2) |>.getD 0
  | .plusOnePower => plusPow
  | .minusOnePower => (extra.find? (·.1 == "minus-one-power")).map (·.2) |>.getD 0
  | .energy => (extra.find? (·.1 == "energy")).map (·.2) |>.getD 0
  | .steam => (extra.find? (·.1 == "steam")).map (·.2) |>.getD 0
  | .aim => (extra.find? (·.1 == "aim")).map (·.2) |>.getD 0
  | .named label => (extra.find? (·.1 == label)).map (·.2) |>.getD 0

/-- Read the original source's counter count from last known information (CR 1.2.3). -/
def LkiSnapshot.counterCount (lki : LkiSnapshot) : CounterKind → Nat :=
  readCounterCount lki.minusDefenseCounters lki.plusPowerCounters lki.extraCounters

/-- Net change in power from the counters on this snapshot. -/
def LkiSnapshot.powerCounterDelta (lki : LkiSnapshot) : Int :=
  Int.ofNat lki.plusPowerCounters - Int.ofNat (lki.counterCount .minusOnePower)

/-- Construct an `LkiSnapshot` from a `CardFace` and basic counters. -/
def LkiSnapshot.ofFace (owner controller : PlayerId) (cardId : Option CardId)
    (face : CardFace) (minusDef plusPow : Nat := 0)
    (extraCounters : List (String × Nat) := []) : LkiSnapshot :=
  { cardId := cardId
    name := face.name
    names := face.splitNames
    owner := owner
    controller := controller
    types := face.types
    subtypes := face.subtypes
    supertypes := face.supertypes
    color := face.color
    extraColors := face.extraColors
    power := face.power
    defense := face.defense
    keywords := face.keywords
    minusDefenseCounters := minusDef
    plusPowerCounters := plusPow
    extraCounters }

end Fab

end

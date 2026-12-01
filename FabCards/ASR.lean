module

public import FabCards.IRA

@[expose] public section

namespace FabCards.ASR

open Fab

/-- Seek Vengeance gains Go Again after an Edge of Autumn attack (CR 8.3.6). -/
def seekVengeance (id : String) (pitch : Nat) (power : Int) : CardDef :=
  { IRA.iraAttackCard id "Seek Vengeance" (.class_ .ninja) pitch 0 power 3 [.combo]
      [.static_ (some (.prevChainLinkNamed "Edge of Autumn")) .self_ (.grantKeyword .goAgain)]
    with sets := [⟨"ASR"⟩] }

/-- Seek Vengeance, red. -/
def ASR_012_R : CardDef := seekVengeance "ASR_012_R" 1 4

/-- Seek Vengeance, blue. -/
def ASR_022_B : CardDef := seekVengeance "ASR_022_B" 3 2

/-- Legacy of Ikaru strengthens a Ninja attack and rewards its hit after Edge of Autumn (CR 7.4, 7.5.4). -/
def ASR_026_B : CardDef :=
  let ninja : CardFilter := { supertypes := [.class_ .ninja] }
  let target := ModScope.obj (.slot 0)
  let draw := Effect.prim (.draw .controller (.const 1))
  { id := ⟨"ASR_026_B"⟩
    front := {
      name := "Legacy of Ikaru", supertypes := [.class_ .ninja], types := [.attackReaction],
      color := some .blue, pitch := some 3, cost := some {}, defense := some 3,
      playEffect := some { targets := [{ kind := .anyAttack, filter := ninja }], body := .seqL [
        .grant target (.addPower (.const 1)) .thisChainLink,
        .grant target (.grantTrigger .onHit (some (.prevChainLinkNamed "Edge of Autumn")) draw) .thisChainLink ] } }
    sets := [⟨"ASR"⟩]
    status := .full }

/-- New logical cards in the requested Ira, Scarlet Revenger deck pool. -/
def cards : List CardDef := [ASR_012_R, ASR_022_B, ASR_026_B]

end FabCards.ASR

end

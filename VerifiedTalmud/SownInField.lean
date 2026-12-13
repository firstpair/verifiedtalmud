import VerifiedTalmud.Catalog

namespace Talmud.SownInField
open Catalog

/- SOURCE: Menachot 71a:6.
MODELING: Use Rav Pappa's objection to an unqualified sowing test and Rava's added field condition, read as rooting by the offering. Equal dates count as ready in this discrete model. -/

def broad (p : Person) (sow : Nat) (omer : Nat) := p=«rav-pappa» ∧ sow≤omer

def narrow (p : Person) (sow : Nat) (root : Nat) (omer : Nat) := p=rava ∧ sow≤omer ∧ root≤omer

theorem prerootCase (sow : Nat) (root : Nat) (omer : Nat) : broad «rav-pappa» sow omer ∧ ¬narrow rava sow root omer ↔ sow≤omer ∧ omer<root := by
  unfold broad narrow at *
  grind

theorem whenNoExampleExists (sow : Nat) (root : Nat) : sow≤root → ((∀ t : Nat, broad «rav-pappa» sow t ↔ narrow rava sow root t) ↔ sow=root) := by
  unfold broad narrow
  intro h
  constructor
  · intro a
    have b := a sow
    grind
  · grind

end Talmud.SownInField

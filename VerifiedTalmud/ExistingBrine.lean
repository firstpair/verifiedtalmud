import VerifiedTalmud.Catalog

namespace Talmud.ExistingBrine
open Catalog

/- SOURCE: Nedarim 52b:13–14.
MODELING: Rava’s proposed counterexample involves brine already separated at the time of the vow. Test chronology, leaving later products unresolved. -/

def existingBrine (p : Person) (separated : Nat) (vow : Nat) := p=rava ∧ (separated<vow)

theorem criterion (separated : Nat) (vow : Nat) (h : existingBrine rava separated vow) (d : Nat) : ¬existingBrine rava (separated+d) vow ↔ vow-separated≤d := by
  unfold existingBrine at *
  grind

theorem consequence (separated : Nat) (vow : Nat) (other : Nat) : existingBrine rava (max separated other) vow ↔ existingBrine rava separated vow ∧ existingBrine rava other vow := by
  unfold existingBrine at *
  grind

end Talmud.ExistingBrine

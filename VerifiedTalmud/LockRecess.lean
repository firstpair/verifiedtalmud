import VerifiedTalmud.Catalog
/-! 101b:9. Abaye’s proposed case, one width measured in whole handbreadths. -/
namespace Talmud.LockRecess
open Catalog

def caseFits (p : Person) (w spare : Nat) := p = «abaye» ∧ w < 4 ∧ 4 ≤ w + spare
theorem needed (w s : Nat) : caseFits «abaye» w s ↔ w < 4 ∧ 4-w ≤ s := by simp [caseFits]; omega
theorem least (w : Nat) (h : w < 4) : caseFits «abaye» w (4-w) ∧ ∀ t < 4-w, ¬ caseFits «abaye» w t := by
  constructor
  · exact (needed _ _).mpr ⟨h,Nat.le_refl _⟩
  · intro t ht hc; exact (Nat.not_le_of_lt ht) ((needed _ _).mp hc).2

end Talmud.LockRecess

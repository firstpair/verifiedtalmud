import VerifiedTalmud.Catalog
/-! 8:3:1. Keep consumption away from home fixed and examine the source requirement alone. -/
namespace Talmud.ParentalShares
open Catalog

def sources (p : Person) (father mother : Nat) := 0 < father ∧ (p = «rabbi-yose-b-yehudah» → 0 < mother)
theorem split (n : Nat) : (∃ f m, f+m = n ∧ sources «rabbi-yose-b-yehudah» f m) ↔ 2 ≤ n := by
  simp only [sources,true_implies]
  constructor
  · rintro ⟨f,m,e,h,k⟩; omega
  · intro h; exact ⟨1,n-1,by omega,by omega,by omega⟩
theorem fixed (n : Nat) (h : 2 ≤ n) : ¬ sources «rabbi-yose-b-yehudah» n 0 ∧ sources «rabbi-yose-b-yehudah» 1 (n-1) := by
  simp [sources]; omega

end Talmud.ParentalShares

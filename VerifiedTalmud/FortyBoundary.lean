import VerifiedTalmud.Catalog

namespace Talmud.FortyBoundary
open Catalog

/- SOURCE: Yevamot 69b:9–11.
MODELING: Use one-based pregnancy days and Hisda’s reply limiting retrospective effects for teruma. Count days through recognition inclusive, assuming continuous consumption. This is a ritual classification. -/

def affected (p : Person) (d noticed : Nat) :=
 p=«rav-chisda» ∧ 40<d ∧ d≤noticed

theorem existsDay (n : Nat) : (∃ d, affected «rav-chisda» d n) ↔ 40<n := by
  unfold affected
  constructor
  · rintro ⟨d,h⟩; grind
  · intro h; exact ⟨n,rfl,h,Nat.le_refl _⟩

theorem more (n k d : Nat) : affected «rav-chisda» d (n+k) ∧ ¬affected «rav-chisda» d n ↔ n<d ∧ 40<d ∧ d≤n+k := by
  unfold affected at *
  grind

end Talmud.FortyBoundary

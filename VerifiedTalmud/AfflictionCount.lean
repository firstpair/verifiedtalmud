import VerifiedTalmud.Catalog

namespace Talmud.AfflictionCount
open Catalog
set_option autoImplicit false

def categories (p : Person) (m n : Nat) := p=«rav-chisda» ∧ (m≤1 ∧ n+m=6)

theorem required (m n : Nat) (x : categories «rav-chisda» m n) : (n=5 ↔ m=1) ∧ (n=6 ↔ m=0) := by
  unfold categories at *
  grind

theorem uniqueness (m n k : Nat) (x : categories «rav-chisda» m n) (y : categories «rav-chisda» k n) : m=k ∧ n≥5 := by
  unfold categories at *
  grind

end Talmud.AfflictionCount

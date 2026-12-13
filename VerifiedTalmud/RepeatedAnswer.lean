import VerifiedTalmud.Catalog

namespace Talmud.RepeatedAnswer
open Catalog
set_option autoImplicit false

def repeatWord (p : Person) (y n : Nat) := p=«rava» ∧ (y≥2 ∨ n≥2)

theorem mixed (y n : Nat) (h : y+n=2) : ¬repeatWord «rava» y n ↔ y=n := by
  unfold repeatWord at *
  grind

theorem single (y n : Nat) (h : repeatWord «rava» y n) (k : y+n≤2) : (y=2 ∧ n=0) ∨ (n=2 ∧ y=0) := by
  unfold repeatWord at *
  grind

end Talmud.RepeatedAnswer

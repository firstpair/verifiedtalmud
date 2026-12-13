import VerifiedTalmud.Catalog

namespace Talmud.FeastPreference
open Catalog
set_option autoImplicit false

def feast (p : Person) (a b : Nat) := p=«rabbi-meir» ∧ (a>b)

theorem distinguish (a b : Nat) (h : feast «rabbi-meir» a b) : ¬(a=b) ∧ ¬feast «rabbi-meir» b a := by
  unfold feast at *
  grind

theorem count (a b : Nat) (h : feast «rabbi-meir» a b) (f : Nat → Nat) (k : ∀ x y, x≤y → f x≤f y) : ¬(f 1=a ∧ f 2=b) := by
  unfold feast at *
  have hk := k 1 2 (by decide)
  clear k
  grind

end Talmud.FeastPreference

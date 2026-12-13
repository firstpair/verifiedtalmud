import VerifiedTalmud.Catalog

namespace Talmud.StrawRemoval
open Catalog
set_option autoImplicit false

/- In Elazar's reading each side fills its own basket. Represent removal
   by height lost on a uniform vertical section measured in handbreadths. -/
def separate (p : Person) (height left right : Nat) :=
  p = «rabbi-elazar-b-pedat» ∧ 10 ≤ height-left-right

theorem budget (h a b : Nat) :
    separate «rabbi-elazar-b-pedat» h a b ↔ 10+a+b ≤ h := by
  simp [separate]
  omega

theorem order_independent (h a b : Nat) :
    separate «rabbi-elazar-b-pedat» h a b ↔ separate «rabbi-elazar-b-pedat» h b a := by
  rw [budget,budget]
  omega

theorem separate_checks_fail (k : Nat) (hk : 0 < k) :
    separate «rabbi-elazar-b-pedat» (10+k) k 0 ∧
    separate «rabbi-elazar-b-pedat» (10+k) 0 k ∧
    ¬separate «rabbi-elazar-b-pedat» (10+k) k k := by
  simp [budget]
  omega

end Talmud.StrawRemoval

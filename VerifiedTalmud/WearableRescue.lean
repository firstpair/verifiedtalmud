import VerifiedTalmud.Catalog

namespace Talmud.WearableRescue
open Catalog
set_option autoImplicit false

def rescue (p : Person) (t : Prop) (n : Nat) := p=«rava» ∧ (n>0 ∧ (t → n≤1))

theorem split (n : Nat) : (rescue «rava» False n ∧ ¬rescue «rava» True n) ↔ 1<n := by
  unfold rescue at *
  grind

theorem repeatPairs (a b : Nat) (h : rescue «rava» True a) (k : rescue «rava» True b) : ¬rescue «rava» True (a+b) ∧ rescue «rava» False (a+b) := by
  unfold rescue at *
  grind

end Talmud.WearableRescue

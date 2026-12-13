import VerifiedTalmud.Catalog

namespace Talmud.PriorStudy
open Catalog
set_option autoImplicit false

def learning (p : Person) (s a : Nat) := p=«rava» ∧ (s<a)

theorem strict (s a : Nat) (h : learning «rava» s a) : 1≤a-s ∧ ¬learning «rava» a s := by
  unfold learning at *
  grind

theorem delay (s a k : Nat) (h : learning «rava» s a) : (learning «rava» (s+k) a ↔ k<a-s) ∧ learning «rava» (s+k) (a+k) := by
  unfold learning at *
  grind

end Talmud.PriorStudy

import VerifiedTalmud.Catalog

namespace Talmud.MinimumAssessment
open Catalog
set_option autoImplicit false

def enough (p : Person) (v s : Nat) := p=«rava» ∧ (s≤v)

theorem combined (a b s : Nat) (h : enough «rava» (a+b) s) (x : ¬ enough «rava» a s) : 0<s-a ∧ s-a≤b := by
  unfold enough at *
  grind

theorem split (a b s : Nat) (h : a+b=2*s) : (enough «rava» a s ∧ enough «rava» b s) ↔ a=b := by
  unfold enough at *
  grind

end Talmud.MinimumAssessment

import VerifiedTalmud.Catalog

namespace Talmud.MeasuredError
open Catalog
set_option autoImplicit false

def undo (p : Person) (c a : Nat) := p=«rava» ∧ c≠a

theorem small (c k : Nat) (h : 0<k) (x : 6*k<c) : undo «rava» c (c-k) ∧ 6*(c-(c-k))<c := by
  unfold undo at *
  grind

theorem correction (c a : Nat) (h : a≤c) : ¬undo «rava» c (a+(c-a)) ∧ (∀ k, k<c-a → undo «rava» c (a+k)) := by
  unfold undo
  constructor
  · grind
  · intro k hk
    grind

end Talmud.MeasuredError

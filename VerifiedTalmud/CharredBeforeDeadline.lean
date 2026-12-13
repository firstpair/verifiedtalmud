import VerifiedTalmud.Catalog

namespace Talmud.CharredBeforeDeadline
open Catalog
set_option autoImplicit false

def exceptional (p : Person) (c t u : Nat) := p=«rava» ∧ c<t ∧ t≤u

theorem delay (c t u k : Nat) (a : exceptional «rava» c t u) : exceptional «rava» (c+k) t u ↔ k<t-c := by
  unfold exceptional at *
  grind

theorem later (c t u k : Nat) (a : exceptional «rava» c t u) : exceptional «rava» c t (u+k) ∧ ¬exceptional «rava» t t (u+k) := by
  unfold exceptional at *
  grind

end Talmud.CharredBeforeDeadline

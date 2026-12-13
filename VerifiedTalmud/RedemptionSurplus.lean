import VerifiedTalmud.Catalog

namespace Talmud.RedemptionSurplus
open Catalog
set_option autoImplicit false

def benefit (p : Person) (d l b : Nat) := p=«rabbi-elazar-b-pedat» ∧ (l≤d ∧ b+l=d)

theorem threshold (d l q : Nat) : benefit «rabbi-elazar-b-pedat» d l q ↔ q≤d ∧ l=d-q := by
  unfold benefit at *
  grind

theorem balance (d l b k : Nat) (x : benefit «rabbi-elazar-b-pedat» d l b) : benefit «rabbi-elazar-b-pedat» (d+k) (l+k) b ∧ (0<b ↔ l<d) := by
  unfold benefit at *
  grind

end Talmud.RedemptionSurplus

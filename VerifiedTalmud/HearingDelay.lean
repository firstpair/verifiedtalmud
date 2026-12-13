import VerifiedTalmud.Catalog

namespace Talmud.HearingDelay
open Catalog
set_option autoImplicit false

def delay (p : Person) (d w : Nat) := p=«rabbi-elazar-b-pedat» ∧ (2≤d ∧ d≤4 ∧ d+1+w=5)

theorem limit (d w : Nat) (h : delay «rabbi-elazar-b-pedat» d w) : (w≤1 ↔ d≥3) ∧ (w=0 ↔ d=4) := by
  unfold delay at *
  grind

theorem advance (d w : Nat) (h : delay «rabbi-elazar-b-pedat» d w) (x : 2<d) : delay «rabbi-elazar-b-pedat» (d-1) (w+1) ∧ ¬delay «rabbi-elazar-b-pedat» (d-1) w := by
  unfold delay at *
  grind

end Talmud.HearingDelay

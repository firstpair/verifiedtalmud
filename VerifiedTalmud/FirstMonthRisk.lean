import VerifiedTalmud.Catalog

namespace Talmud.FirstMonthRisk
open Catalog
set_option autoImplicit false

def early (p : Person) (d : Nat) := p=«rabbi-elazar-b-pedat» ∧ d<30

theorem remaining (d k : Nat) (x : early «rabbi-elazar-b-pedat» d) : early «rabbi-elazar-b-pedat» (d+k) ↔ k<30-d := by
  unfold early at *
  grind

theorem boundary (d : Nat) : early «rabbi-elazar-b-pedat» d ∧ ¬early «rabbi-elazar-b-pedat» (d+1) ↔ d=29 := by
  unfold early at *
  grind

end Talmud.FirstMonthRisk

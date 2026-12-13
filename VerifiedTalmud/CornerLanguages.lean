import VerifiedTalmud.Catalog

namespace Talmud.CornerLanguages
open Catalog
set_option autoImplicit false

def total (p : Person) (c n : Nat) := p=«rabbi-shimon-b-lakish» ∧ n=c*700

theorem recover (c n : Nat) (a : total «rabbi-shimon-b-lakish» c n) : (n=2800 ↔ c=4) ∧ n=10*(70*c) := by
  unfold total at *
  grind

theorem subset (c k n : Nat) (x : total «rabbi-shimon-b-lakish» c n) (a : k≤c) : total «rabbi-shimon-b-lakish» (c-k) (n-700*k) ∧ (n=700*k ↔ c=k) := by
  unfold total at *
  grind

end Talmud.CornerLanguages

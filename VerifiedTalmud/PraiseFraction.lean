import VerifiedTalmud.Catalog

namespace Talmud.PraiseFraction
open Catalog
set_option autoImplicit false

def partialPraise (p : Person) (n t : Nat) := p=«rabbi-elazar-b-pedat» ∧ (2*n<t)

theorem remainder (n t : Nat) (h : partialPraise «rabbi-elazar-b-pedat» n t) : n<t-n ∧ n+1≤t-n := by
  unfold partialPraise at *
  grind

theorem addition (n t k : Nat) (h : partialPraise «rabbi-elazar-b-pedat» n t) : (¬partialPraise «rabbi-elazar-b-pedat» (n+k) t ↔ t-2*n≤2*k) := by
  unfold partialPraise at *
  grind

end Talmud.PraiseFraction

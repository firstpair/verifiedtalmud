import VerifiedTalmud.Catalog

namespace Talmud.RevenueDates
open Catalog
set_option autoImplicit false

def later (p : Person) (a w : Nat) := p=«rabbi-yose-b-chanina» ∧ w≤a

theorem split (w a f : Nat) : ¬later «rabbi-yose-b-chanina» a w ∧ later «rabbi-yose-b-chanina» f w ↔ a<w ∧ w≤f := by
  unfold later at *
  grind

theorem duration (w a f : Nat) (x : ¬later «rabbi-yose-b-chanina» a w) (y : later «rabbi-yose-b-chanina» f w) : a<f ∧ (w-a)+(f-w)=f-a := by
  unfold later at *
  grind

end Talmud.RevenueDates

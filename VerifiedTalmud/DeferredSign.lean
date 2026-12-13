import VerifiedTalmud.Catalog

namespace Talmud.DeferredSign
open Catalog
set_option autoImplicit false

def promise (p : Person) (f d s : Nat) := p=«king-david» ∧ (f≤d ∧ d<s)

theorem delay (f d s : Nat) (x : promise «king-david» f d s) : f<s ∧ s-f>d-f := by
  unfold promise at *
  grind

theorem boundary (f s : Nat) : (∃ d, promise «king-david» f d s) ↔ f<s := by
  unfold promise at *
  grind

end Talmud.DeferredSign

import VerifiedTalmud.Catalog

namespace Talmud.FiberMatch
open Catalog
set_option autoImplicit false

def fiber (p : Person) (f g : Nat) := p=«rava» ∧ (f≤1 ∨ f=g)

theorem mismatch (f g h : Nat) (x : fiber «rava» f g) (y : fiber «rava» f h) (z : g≠h) : f≤1 := by
  unfold fiber at *
  grind

theorem reverseUse (f g : Nat) : (fiber «rava» f g ∧ ¬fiber «rava» g f) ↔ f≤1 ∧ 1<g := by
  unfold fiber at *
  grind

end Talmud.FiberMatch

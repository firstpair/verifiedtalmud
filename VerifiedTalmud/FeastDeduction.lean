import VerifiedTalmud.Catalog

namespace Talmud.FeastDeduction
open Catalog
set_option autoImplicit false

def payable (p : Person) (g a : Nat) := p=«abaye» ∧ (g≤2 ∧ a=0 ∨ 2<g ∧ g≤8 ∧ 2*a=g)

theorem large (g a : Nat) (x : payable «abaye» g a) : (0<a ↔ 2<g) ∧ a≤4 := by
  unfold payable at *
  grind

theorem recover (g h a : Nat) (x : payable «abaye» g a) (y : payable «abaye» h a) (z : g≠h) : a=0 ∧ g≤2 ∧ h≤2 := by
  unfold payable at *
  grind

end Talmud.FeastDeduction

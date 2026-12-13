import VerifiedTalmud.Catalog

namespace Talmud.ThreeHandbreadths
open Catalog
set_option autoImplicit false

def site (p : Person) (d u : Nat) (r : Prop) := p=«rabbi-elazar-b-azaryah» ∧ (3≤d ∨ 3≤u ∨ r)

theorem rock (d u : Nat) : (site «rabbi-elazar-b-azaryah» d u True ∧ ¬site «rabbi-elazar-b-azaryah» d u False) ↔ d≤2 ∧ u≤2 := by
  unfold site at *
  grind

theorem step (d u : Nat) (r : Prop) : (¬site «rabbi-elazar-b-azaryah» d u r ∧ site «rabbi-elazar-b-azaryah» (d+1) u r) ↔ d=2 ∧ u<3 ∧ ¬r := by
  unfold site at *
  grind

end Talmud.ThreeHandbreadths

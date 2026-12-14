import VerifiedTalmud.Catalog

namespace Talmud.KindsOfBite
open Catalog
set_option autoImplicit false

def scope (p : Person) (d s i g : Prop) := p=«rabbi-levi» ∧ (d ∧ s ∧ (g ↔ i))

theorem compatible (d s i g : Prop) (x : scope «rabbi-levi» d s i g) (h : ¬i) : (d ∧ s) ∧ ¬g := by
  unfold scope at *
  grind

theorem test (d s i u : Prop) (x : scope «rabbi-levi» d s i u) (z : Prop) : (¬(u ↔ z)) ↔ (i ↔ ¬z) := by
  unfold scope at *
  grind

end Talmud.KindsOfBite

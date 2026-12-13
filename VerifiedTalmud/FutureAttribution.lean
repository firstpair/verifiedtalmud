import VerifiedTalmud.Catalog

namespace Talmud.FutureAttribution
open Catalog
set_option autoImplicit false

def test (p : Person) (j s : Prop) := p=«rabbi-meir» ∧ (j ∧ ¬s)

theorem contrast (j s : Prop) (x : test «rabbi-meir» j s) (f : Prop → Prop) (y : f True ↔ j) : ¬(f True ↔ s) ∧ ¬(j ↔ s) := by
  unfold test at *
  grind

theorem qualifier (j s u v : Prop) (h : test «rabbi-meir» j s) (a : u ↔ j) (b : v ↔ s) : ¬(u → v) ∧ (v → u) := by
  unfold test at *
  grind

end Talmud.FutureAttribution

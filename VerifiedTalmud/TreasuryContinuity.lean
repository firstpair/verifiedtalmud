import VerifiedTalmud.Catalog

namespace Talmud.TreasuryContinuity
open Catalog
set_option autoImplicit false

def treasury (p : Person) (d u v : Prop) := p=«rav-pappa» ∧ (d ∧ v ∧ (u → (d → ¬v)))

theorem counterexample (d u v : Prop) (x : treasury «rav-pappa» d u v) : ¬u ∧ ¬(v → ¬d) := by
  unfold treasury at *
  grind

theorem scope (d u v : Prop) (s : Prop) (x : treasury «rav-pappa» d u v) (k : s → (d → ¬v)) : ¬s ∧ ¬u := by
  unfold treasury at *
  grind

end Talmud.TreasuryContinuity

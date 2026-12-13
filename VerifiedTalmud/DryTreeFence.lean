import VerifiedTalmud.Catalog

namespace Talmud.DryTreeFence
open Catalog
set_option autoImplicit false

def analogy (p : Person) (d f v : Prop) := p=«rabbi-meir» ∧ ((d → f ∧ ¬v))

theorem invalid (d f v : Prop) (x : analogy «rabbi-meir» d f v) (a : d) : ¬(f → v) ∧ ¬(v ↔ f) := by
  unfold analogy at *
  grind

theorem fence (d f v : Prop) (x : analogy «rabbi-meir» d f v) (h : f → v) : ¬d ∧ analogy «rabbi-meir» False f v := by
  unfold analogy at *
  grind

end Talmud.DryTreeFence

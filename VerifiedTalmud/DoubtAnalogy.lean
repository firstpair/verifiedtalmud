import VerifiedTalmud.Catalog

namespace Talmud.DoubtAnalogy
open Catalog
set_option autoImplicit false

def analogy (p : Person) (d g : Prop) := p=«rabbi-yonah» ∧ (d → g)

theorem test (d g : Prop) : (analogy «rabbi-yonah» d g ∧ analogy «rabbi-yonah» d (¬g)) ↔ ¬d := by
  unfold analogy at *
  grind

theorem separate (d g : Prop) (h : analogy «rabbi-yonah» d g) (x : ¬g) : ¬d ∧ analogy «rabbi-yonah» (¬d) (¬g) := by
  unfold analogy at *
  grind

end Talmud.DoubtAnalogy

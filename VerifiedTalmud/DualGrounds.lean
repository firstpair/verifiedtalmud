import VerifiedTalmud.Catalog

namespace Talmud.DualGrounds
open Catalog
set_option autoImplicit false

def analogy (p : Person) (s y : Prop) := p=«rabbi-tarfon» ∧ ((s → y))

theorem apply (s y : Prop) (x : analogy «rabbi-tarfon» s y) (h : s) : y ∧ ¬analogy «rabbi-tarfon» s False := by
  unfold analogy at *
  grind

theorem direction (s : Prop) : (analogy «rabbi-tarfon» s True ∧ analogy «rabbi-tarfon» s False) ↔ ¬s := by
  unfold analogy at *
  grind

end Talmud.DualGrounds

import VerifiedTalmud.Catalog

namespace Talmud.ManumissionText
open Catalog
set_option autoImplicit false

def analogy (p : Person) (a m y : Prop) := p=«rabbi-yehoshua-b-levi» ∧ ((m → (y ↔ a)) ∧ (¬m → y))

theorem adult (a m : Prop) (x : a) : analogy «rabbi-yehoshua-b-levi» a m True ∧ ¬analogy «rabbi-yehoshua-b-levi» a m False := by
  unfold analogy at *
  grind

theorem minor (m y : Prop) : analogy «rabbi-yehoshua-b-levi» False m y ↔ (y ↔ ¬m) := by
  unfold analogy at *
  grind

end Talmud.ManumissionText

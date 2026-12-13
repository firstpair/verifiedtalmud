import VerifiedTalmud.Catalog

namespace Talmud.RoastingReadings
open Catalog
set_option autoImplicit false

def explanation (p : Person) (v c q : Prop) := p=«rabbi-yose-hagelili» ∧ ((q ↔ v ∧ ¬c))

theorem diagnostic (v c q : Prop) (x : explanation «rabbi-yose-hagelili» v c q) (h : q) : v ∧ ¬c ∧ ¬explanation «rabbi-yose-hagelili» False c q := by
  unfold explanation at *
  grind

theorem obstruction (c q : Prop) : (explanation «rabbi-yose-hagelili» True c q ∧ explanation «rabbi-yose-hagelili» False c q) ↔ c ∧ ¬q := by
  unfold explanation at *
  grind

end Talmud.RoastingReadings

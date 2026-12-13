import VerifiedTalmud.Catalog

namespace Talmud.CuttingAnalogy
open Catalog
set_option autoImplicit false

def analogy (p : Person) (s c i : Prop) := p=«rabbi-yehoshua-b-hananyah» ∧ (s ∧ (c ∨ i))

theorem preparation (s c : Prop) : (analogy «rabbi-yehoshua-b-hananyah» s c True ∧ ¬analogy «rabbi-yehoshua-b-hananyah» s c False) ↔ s ∧ ¬c := by
  unfold analogy at *
  grind

theorem kind (c i : Prop) : ¬analogy «rabbi-yehoshua-b-hananyah» False c i ∧ (analogy «rabbi-yehoshua-b-hananyah» True c i ↔ c ∨ i) := by
  unfold analogy at *
  grind

end Talmud.CuttingAnalogy

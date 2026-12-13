import VerifiedTalmud.Catalog

namespace Talmud.SaggingEvidence
open Catalog
set_option autoImplicit false

def known (p : Person) (l s w u : Prop) := p=«rabbi-yehoshua-b-levi» ∧ (((l ∨ s) → u) ∧ (w → ¬l ∧ ¬s))

theorem compatible (l s w : Prop) : (known «rabbi-yehoshua-b-levi» l s w True ∧ known «rabbi-yehoshua-b-levi» l s w False) ↔ ¬l ∧ ¬s := by
  unfold known at *
  grind

theorem ambiguity (l s w u : Prop) (x : known «rabbi-yehoshua-b-levi» l s w u) (y : w) : known «rabbi-yehoshua-b-levi» l s w (¬u) := by
  unfold known at *
  grind

end Talmud.SaggingEvidence

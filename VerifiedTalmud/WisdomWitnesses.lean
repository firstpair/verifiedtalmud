import VerifiedTalmud.Catalog

namespace Talmud.WisdomWitnesses
open Catalog
set_option autoImplicit false

def verses (p : Person) (t n d s : Prop) := p=«rabbi-yehoshua-b-levi» ∧ ((t → s) ∧ (n → s) ∧ (d → s))

theorem combination (t n d s : Prop) : verses «rabbi-yehoshua-b-levi» t n d s ↔ ((t ∨ n ∨ d) → s) := by
  unfold verses at *
  grind

theorem converse (s : Prop) : (verses «rabbi-yehoshua-b-levi» True False False s ∧ verses «rabbi-yehoshua-b-levi» False False False s) ↔ s := by
  unfold verses at *
  grind

end Talmud.WisdomWitnesses

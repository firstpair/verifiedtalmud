import VerifiedTalmud.Catalog

namespace Talmud.UnfoundedCursePremise
open Catalog
set_option autoImplicit false

def addressed (p : Person) (k a : Prop) := p=«king-david» ∧ (k ∧ ¬a)

theorem silence (k a : Prop) (h : ¬a) : (addressed «king-david» k a ↔ k) ∧ ¬addressed «king-david» False a := by
  unfold addressed at *
  grind

theorem release (k a : Prop) (h : ¬addressed «king-david» k a) : (k → a) ∧ (¬a → ¬k) := by
  unfold addressed at *
  grind

end Talmud.UnfoundedCursePremise

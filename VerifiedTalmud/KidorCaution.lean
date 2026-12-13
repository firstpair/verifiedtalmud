import VerifiedTalmud.Catalog

namespace Talmud.KidorCaution
open Catalog
set_option autoImplicit false

def caution (p : Person) (s w : Prop) := p=«rabbi-meir» ∧ s ∧ ¬w

theorem independent (s w : Prop) (h : caution «rabbi-meir» s w) : ¬(s → w) ∧ ¬(¬w → ¬s) := by
  unfold caution at *
  grind

theorem limit (s w : Prop) (h : caution «rabbi-meir» s w) (f : Prop → Prop) : ¬(f s ↔ s) ∨ ¬(f s ↔ w) := by
  unfold caution at *
  grind

end Talmud.KidorCaution

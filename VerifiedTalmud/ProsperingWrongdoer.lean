import VerifiedTalmud.Catalog

namespace Talmud.ProsperingWrongdoer
open Catalog
set_option autoImplicit false

def applies (p : Person) (a h f : Prop) := p=«rabbi-yitzhak» ∧ ((¬a ∧ ¬h) ∨ (a ∧ h ∧ f))

theorem heaven (a h f : Prop) (k : h) : (applies «rabbi-yitzhak» a h f ↔ a ∧ f) ∧ ¬applies «rabbi-yitzhak» False h f := by
  unfold applies at *
  grind

theorem distinct (h f : Prop) : ¬(applies «rabbi-yitzhak» True h f ∧ applies «rabbi-yitzhak» False h f) ∧ ((applies «rabbi-yitzhak» True h f ∨ applies «rabbi-yitzhak» False h f) ↔ (h → f)) := by
  unfold applies at *
  grind

end Talmud.ProsperingWrongdoer

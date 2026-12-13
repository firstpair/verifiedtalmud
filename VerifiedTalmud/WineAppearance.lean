import VerifiedTalmud.Catalog

namespace Talmud.WineAppearance
open Catalog
set_option autoImplicit false

def eligible (p : Person) (d r t a : Prop) := p=«rabbi-chiyya» ∧ (((d ∨ r) ∧ t ∧ a))

theorem mixed (t a : Prop) : (eligible «rabbi-chiyya» True False t a ∧ eligible «rabbi-chiyya» False True t a) ↔ t ∧ a := by
  unfold eligible at *
  grind

theorem failure (d r t a : Prop) (x : d ∨ r) (y : ¬eligible «rabbi-chiyya» d r t a) (h : t) : ¬a ∧ eligible «rabbi-chiyya» d r t True := by
  unfold eligible at *
  grind

end Talmud.WineAppearance

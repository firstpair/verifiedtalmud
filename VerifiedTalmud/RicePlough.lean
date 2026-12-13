import VerifiedTalmud.Catalog

namespace Talmud.RicePlough
open Catalog
set_option autoImplicit false

def operations (p f h : Prop) := ((p → f ∧ h) ∧ (¬p → ¬f ∧ ¬h))

theorem linked (p f h : Prop) (x : operations p f h) : (f ↔ h) ∧ (h ↔ p) := by
  unfold operations at *
  grind

theorem cutoff (p f h g a : Prop) (x : operations p f h) (y : operations (¬p) g a) : (f ↔ ¬g) ∧ (h ↔ ¬a) := by
  unfold operations at *
  grind

end Talmud.RicePlough

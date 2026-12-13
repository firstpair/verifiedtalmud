import VerifiedTalmud.Catalog

namespace Talmud.ChickStatus
open Catalog
set_option autoImplicit false

def reading (p : Person) (e m f h : Prop) := p=«rav» ∧ ((m → e) ∧ (f → e) ∧ (h → e))

theorem elimination (m f h : Prop) (x : reading «rav» False m f h) : ¬m ∧ ¬f ∧ ¬h := by
  unfold reading at *
  grind

theorem restriction (m f h : Prop) : (¬ reading «rav» False m f h ∧ (h → False)) ↔ (m ∨ f) ∧ ¬h := by
  unfold reading at *
  grind

end Talmud.ChickStatus

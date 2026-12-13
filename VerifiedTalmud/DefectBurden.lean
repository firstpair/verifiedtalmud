import VerifiedTalmud.Catalog

namespace Talmud.DefectBurden
open Catalog
set_option autoImplicit false

def burden (p : Person) (d f h : Prop) := p=«rabbi-yochanan-b-napacha» ∧ ((d → f) ∧ (f → ¬h))

theorem different (d f h : Prop) (x : burden «rabbi-yochanan-b-napacha» d f h) (q : h) : ¬d ∧ ¬f := by
  unfold burden at *
  grind

theorem scope (d h : Prop) : (burden «rabbi-yochanan-b-napacha» d True h ∨ burden «rabbi-yochanan-b-napacha» d False h) ↔ ¬(d ∧ h) := by
  unfold burden at *
  grind

end Talmud.DefectBurden

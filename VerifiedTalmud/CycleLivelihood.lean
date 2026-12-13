import VerifiedTalmud.Catalog

namespace Talmud.CycleLivelihood
open Catalog
set_option autoImplicit false

def readings (p : Person) (h s l r : Prop) := p=«rabbi-chiyya» ∧ ((l ↔ h ∨ s) ∧ (h → ¬r))

theorem prior (h s l r : Prop) (x : readings «rabbi-chiyya» h s l r) (y : h) : l ∧ ¬r := by
  unfold readings at *
  grind

theorem side (h : Prop) : (readings «rabbi-chiyya» h True True True ∧ readings «rabbi-chiyya» h True True False) ↔ ¬h := by
  unfold readings at *
  grind

end Talmud.CycleLivelihood

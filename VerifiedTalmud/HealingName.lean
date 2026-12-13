import VerifiedTalmud.Catalog

namespace Talmud.HealingName
open Catalog
set_option autoImplicit false

def readings (n h u : Prop) := ((¬n → ¬u) ∧ (h → u))

theorem place (n h u : Prop) (x : readings n h u) (y : h) : n ∧ u := by
  unfold readings at *
  grind

theorem escape (n h : Prop) : (readings n h False ∨ readings n h True) ↔ n ∨ ¬h := by
  unfold readings at *
  grind

end Talmud.HealingName

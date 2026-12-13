import VerifiedTalmud.Catalog

namespace Talmud.LotIntent
open Catalog
set_option autoImplicit false

def comparison (p : Person) (s d h : Prop) := p=«lot» ∧ (s ∧ d ∧ ¬h)

theorem path (s d h : Prop) (x : comparison «lot» s d h) : ¬(s → (d ↔ h)) ∧ ¬(d → h) := by
  unfold comparison at *
  grind

theorem challenge (s d h : Prop) (x : s) (y : d) : ¬comparison «lot» s d h ↔ h := by
  unfold comparison at *
  grind

end Talmud.LotIntent

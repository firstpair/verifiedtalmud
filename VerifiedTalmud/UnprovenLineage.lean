import VerifiedTalmud.Catalog

namespace Talmud.UnprovenLineage
open Catalog
set_option autoImplicit false

def retained (u h : Prop) := (u ∧ ¬h)

theorem scope (u : Prop) : (retained u False ∧ ¬ retained u True) ↔ u := by
  unfold retained at *
  grind

theorem failure (u h : Prop) (a : u ∨ ¬h) : ¬ retained u h ↔ (u ↔ h) := by
  unfold retained at *
  grind

end Talmud.UnprovenLineage

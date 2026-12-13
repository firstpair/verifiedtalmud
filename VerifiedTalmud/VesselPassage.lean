import VerifiedTalmud.Catalog

namespace Talmud.VesselPassage
open Catalog
set_option autoImplicit false

def redundant (p : Person) (v u : Prop) := p=«rava» ∧ v ∧ u

theorem counter (v u : Prop) (h : v) : ¬redundant «rava» v u ↔ ¬u := by
  unfold redundant at *
  grind

theorem independent (u : Prop) : ¬redundant «rava» True u ∧ ¬redundant «rava» False u ↔ ¬u := by
  unfold redundant at *
  grind

end Talmud.VesselPassage

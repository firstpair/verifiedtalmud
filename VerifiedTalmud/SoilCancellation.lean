import VerifiedTalmud.Catalog

namespace Talmud.SoilCancellation
open Catalog
set_option autoImplicit false

def special (p : Person) (g c : Prop) := p=«rabbi-yitzhak» ∧ g ∧ c

theorem limit (g c : Prop) : g ∧ ¬special «rabbi-yitzhak» g c ↔ g ∧ ¬c := by
  unfold special at *
  grind

theorem compare (g c d : Prop) (h : special «rabbi-yitzhak» g c) : special «rabbi-yitzhak» g d ↔ (c ↔ d) := by
  unfold special at *
  grind

end Talmud.SoilCancellation

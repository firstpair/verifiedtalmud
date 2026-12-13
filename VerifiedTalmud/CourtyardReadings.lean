import VerifiedTalmud.Catalog

namespace Talmud.CourtyardReadings
open Catalog
set_option autoImplicit false

def access (e a b : Prop) := ((e → a ∧ b) ∧ (¬e → ¬a ∧ ¬b))

theorem symmetry (e a b : Prop) (x : access e a b) : (a ↔ b) ∧ (b ↔ e) := by
  unfold access at *
  grind

theorem mixed (e a : Prop) : ¬access e a (¬a) ∧ (access e a a ↔ (e ↔ a)) := by
  unfold access at *
  by_cases h : e <;> grind

end Talmud.CourtyardReadings

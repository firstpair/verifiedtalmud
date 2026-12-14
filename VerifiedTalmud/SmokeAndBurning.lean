import VerifiedTalmud.Catalog

namespace Talmud.SmokeAndBurning
open Catalog
set_option autoImplicit false

def signs (s b i : Prop) := ((s ∧ b → i) ∧ (¬s ∧ ¬b → ¬i))

theorem mixed (s b : Prop) : (signs s b True ∧ signs s b False) ↔ ¬(s ↔ b) := by
  unfold signs at *
  grind

theorem complete (s b i : Prop) (x : signs s b i) (h : s ↔ b) : (i ↔ s) ∧ (i ↔ b) := by
  unfold signs at *
  grind

end Talmud.SmokeAndBurning

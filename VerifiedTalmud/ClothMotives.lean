import VerifiedTalmud.Catalog

namespace Talmud.ClothMotives
open Catalog
set_option autoImplicit false

def motives (f h a : Prop) := ((f ∧ ¬h → a) ∧ (h ∧ ¬f → ¬a))

theorem ambiguity (f h : Prop) : (motives f h True ∧ motives f h False) ↔ (f ↔ h) := by
  unfold motives at *
  grind

theorem readings (f h : Prop) (x : f ∨ h) : motives f h f ∧ motives f h (¬h) ∧ ((f ↔ ¬h) ↔ ¬(f ∧ h)) := by
  unfold motives at *
  grind

end Talmud.ClothMotives

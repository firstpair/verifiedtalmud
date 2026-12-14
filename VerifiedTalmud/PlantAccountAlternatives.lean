import VerifiedTalmud.Catalog

namespace Talmud.PlantAccountAlternatives
open Catalog
set_option autoImplicit false

def firstFallback (y c : Prop) := (¬y ∧ c)

theorem priority (y c : Prop) (h : firstFallback y c) : ¬firstFallback c y ∧ ¬y := by
  unfold firstFallback at *
  grind

theorem exhaust (y c : Prop) (h : ¬y) (k : ¬firstFallback y c) : ¬c ∧ ¬firstFallback c y := by
  unfold firstFallback at *
  grind

end Talmud.PlantAccountAlternatives

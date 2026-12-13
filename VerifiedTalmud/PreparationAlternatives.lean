import VerifiedTalmud.Catalog

namespace Talmud.PreparationAlternatives
open Catalog

/- SOURCE: Chullin 14a:3–5.
MODELING: Use Abaye’s proposed continuity of human use and Abba’s exclusive breeding reply before the alternative dual-purpose explanation. Hold present human use fixed. -/

def continuity (p : Person) (priorFood : Prop) (prepared : Prop) := p=abaye ∧ (priorFood → prepared)

def reply (priorFood : Prop) (breedingOnly : Prop) := breedingOnly → ¬priorFood

theorem necessaryDenial (priorFood : Prop) (prepared : Prop) : continuity abaye priorFood prepared → ¬prepared → ¬priorFood := by
  unfold continuity at *
  grind

theorem contraryInference (priorFood : Prop) (prepared : Prop) (breedingOnly : Prop) : reply priorFood breedingOnly → priorFood → ¬prepared → ¬continuity abaye priorFood prepared ∧ ¬breedingOnly := by
  unfold continuity reply at *
  grind

end Talmud.PreparationAlternatives

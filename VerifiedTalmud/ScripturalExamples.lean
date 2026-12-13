import VerifiedTalmud.Catalog

namespace Talmud.ScripturalExamples
open Catalog

/- SOURCE: Sanhedrin 60b:4–6.
MODELING: Abaye treats sprinkling as already included under libation. Count represented categories rather than occurrences, assuming no other overlaps. -/

def scripturalExamples (p : Person) (distinct : Nat) (sprinkling : Nat) (libation : Nat) := p=abaye ∧ (sprinkling≤1 ∧ libation≤1 ∧ ((distinct=0 ∧ sprinkling+libation=0) ∨ (distinct=1 ∧ 0<sprinkling+libation)))

theorem criterion (distinct : Nat) (sprinkling : Nat) (libation : Nat) (h : scripturalExamples abaye distinct sprinkling libation) : distinct<sprinkling+libation ↔ sprinkling=1 ∧ libation=1 := by
  unfold scripturalExamples at *
  grind

theorem consequence (distinct : Nat) (sprinkling : Nat) (libation : Nat) (h : scripturalExamples abaye distinct sprinkling libation) (s : sprinkling=1) : distinct=1 := by
  unfold scripturalExamples at *
  grind

end Talmud.ScripturalExamples

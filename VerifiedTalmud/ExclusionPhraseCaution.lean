import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Nedarim 1:1:1. Rabbi Akiva hesitates toward stringency on an exclusion formula after the clear separation formulas.
MODEL: Compare action under caution with acting only on a clear prohibition. Use c for an established restrictive formula and d for the doubtful expression. Do not turn the precaution into a definitive legal equivalence.
-/
namespace Talmud.ExclusionPhraseCaution
open Catalog

def test (v : Person) (s c d : Prop) := v=«rabbi-akiva» ∧ (c ∨ (s ∧ d))

theorem criterion (c d : Prop) :
    test «rabbi-akiva» True c d ∧ ¬test «rabbi-akiva» False c d ↔ d ∧ ¬c := by
  simp [test] at * <;> grind

theorem boundary (s c : Prop) :
    test «rabbi-akiva» s c True ∧ ¬test «rabbi-akiva» s c False ↔ s ∧ ¬c := by
  simp [test] at * <;> grind

end Talmud.ExclusionPhraseCaution

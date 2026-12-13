import VerifiedTalmud.Catalog

/-!
SOURCE: Berakhot 8a:19. Abaye moves from synagogue prayer to praying where he studies after hearing the teaching about the four cubits of halakha.
MODEL: Represent the two practices by site equality. Hold the study and synagogue sites fixed for the comparison.
-/
namespace Talmud.AbayeStudyLocation
open Catalog

def test (v : Person) (later : Prop) (study synagogue prayer : Nat) := v=«abaye» ∧ ((later ∧ prayer=study) ∨ (¬later ∧ prayer=synagogue))

theorem criterion (s y : Nat) :
    (∃ p, test «abaye» True s y p ∧ test «abaye» False s y p) ↔ s=y := by
  simp [test] at * <;> grind

theorem boundary (s y a b : Nat) (h : test «abaye» False s y a) (k : test «abaye» True s y b) :
    a≠b ↔ s≠y := by
  simp [test] at * <;> grind

end Talmud.AbayeStudyLocation

import VerifiedTalmud.Catalog

/-!
SOURCE: Sotah 45a:23-25. The question to Abaye separates concealment below from floating above.
MODEL: For each level test eligibility to measure there by absence of its stated disqualification. Do not choose an answer or exclude the logically possible fourth combination.
-/
namespace Talmud.StackedMeasurementOptions
open Catalog

def test (v : Person) (u c f : Prop) := v=«abaye» ∧ ((u ∧ ¬f) ∨ (¬u ∧ ¬c))

theorem criterion (c f : Prop) :
    (test «abaye» True c f ∨ test «abaye» False c f) ∧ ¬(test «abaye» True c f ∧ test «abaye» False c f) ↔ ¬(c ↔ f) := by
  simp [test] at * <;> grind

theorem boundary (c f : Prop) :
    (¬test «abaye» True c f ∧ ¬test «abaye» False c f ↔ c ∧ f) ∧ (test «abaye» True c f ∧ test «abaye» False c f ↔ ¬(c ∨ f)) := by
  simp [test] at * <;> grind

end Talmud.StackedMeasurementOptions

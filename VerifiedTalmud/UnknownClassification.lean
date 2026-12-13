import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Niddah 3:2:1. Meir applies both observances when classification is unknown in the listed animal forms.
MODEL: Express a permitted course as satisfying every still possible requirement. Keep the Sages’ human-form objection outside this comparison.
-/
namespace Talmud.UnknownClassification
open Catalog

def test (v : Person) (possibleA possibleB meetsA meetsB : Prop) := v=«rabbi-meir» ∧ (possibleA → meetsA) ∧ (possibleB → meetsB)

theorem criterion (a b : Prop) :
    test «rabbi-meir» True True a b ↔ test «rabbi-meir» True False a b ∧ test «rabbi-meir» False True a b := by
  simp [test] at * <;> grind

theorem boundary (a b : Prop) :
    test «rabbi-meir» True False a b ∧ ¬test «rabbi-meir» True True a b ↔ a ∧ ¬b := by
  simp [test] at * <;> grind

end Talmud.UnknownClassification

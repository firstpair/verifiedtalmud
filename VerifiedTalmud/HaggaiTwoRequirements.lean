import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Ketubot 1:3:5. Rabbi Haggai’s proposed withdrawal turns on a verse read as requiring qualification in two respects.
MODEL: Use abstract qualifications only. The two-part requirement tests the objection, leaving the suggested reinterpretation and later question unresolved.
-/
namespace Talmud.HaggaiTwoRequirements
open Catalog

def test (v : Person) (a b : Prop) := v=«rabbi-haggai» ∧ (a ∧ b)

theorem criterion (a b : Prop) :
    ¬test «rabbi-haggai» a b ∧ test «rabbi-haggai» a True ↔ a ∧ ¬b := by
  simp [test] at * <;> grind

theorem boundary (a b : Prop) :
    (test «rabbi-haggai» True b ∨ test «rabbi-haggai» a True) ∧ ¬test «rabbi-haggai» a b ↔ (a ↔ ¬b) := by
  simp [test] at * <;> grind

end Talmud.HaggaiTwoRequirements

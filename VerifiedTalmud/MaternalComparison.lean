import VerifiedTalmud.Catalog

/-!
SOURCE: Bekhorot 17a:9-10. The first reconstruction compares Rabbi Meir’s maternal reference with the grandmother as reference for resemblance.
MODEL: Use two appearance classes. Do not combine with the alternative on the following line.
-/
namespace Talmud.MaternalComparison
open Catalog

def test (v : Person) (child mother elder : Prop) (nearer : Prop) := v=«rabbi-meir» ∧ (nearer ∧ (child ↔ mother) ∨ ¬nearer ∧ (child ↔ elder))

theorem criterion (c m e : Prop) :
    (test «rabbi-meir» c m e True ↔ test «rabbi-meir» c m e False) ↔ (m ↔ e) := by
  simp [test] at * <;> grind

theorem boundary (c m e : Prop) :
    test «rabbi-meir» c m e True ∧ ¬test «rabbi-meir» c m e False ↔ (c ↔ m) ∧ (m ↔ ¬e) := by
  simp [test] at * <;> grind

end Talmud.MaternalComparison

import VerifiedTalmud.Catalog

/-!
SOURCE: Shabbat 85b:3. Rav Sheshet treats intermingling as defeating the row while Rav Asi disagrees.
MODEL: Test a candidate separating row under the first treatment. Compare the rival reading without choosing among namesakes or extending the objection about trailing growth.
-/
namespace Talmud.FurrowIntermingling
open Catalog

def test (v : Person) (r i : Prop) := v=«rav-sheshet» ∧ (r ∧ ¬i)

theorem criterion (r i : Prop) :
    r ∧ ¬test «rav-sheshet» r i ↔ r ∧ i := by
  simp [test] at * <;> grind

theorem boundary (r i j : Prop) :
    test «rav-sheshet» r (i ∨ j) ↔ test «rav-sheshet» r i ∧ test «rav-sheshet» r j := by
  simp [test] at * <;> grind

end Talmud.FurrowIntermingling

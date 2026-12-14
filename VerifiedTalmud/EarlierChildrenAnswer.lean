import VerifiedTalmud.Catalog

/-!
SOURCE: Sanhedrin 93b:15. Rav Nahman bar Yitzhak invokes earlier children who died to explain the comparison.
MODEL: Contrast literal incapacity with a prior family followed by loss as alternative resolutions of the phrase. No historical determination.
-/
namespace Talmud.EarlierChildrenAnswer
open Catalog

def test (v : Person) (i f l : Prop) := v=«rav-nahman-b-yitzhak» ∧ (i ∨ f ∧ l)

theorem criterion (f l : Prop) :
    test «rav-nahman-b-yitzhak» True f l ∧ ¬test «rav-nahman-b-yitzhak» False f l ↔ ¬f ∨ ¬l := by
  simp [test] at * <;> grind

theorem boundary (i f l : Prop) :
    test «rav-nahman-b-yitzhak» i f l ∧ ¬test «rav-nahman-b-yitzhak» i f False ↔ ¬i ∧ f ∧ l := by
  simp [test] at * <;> grind

end Talmud.EarlierChildrenAnswer

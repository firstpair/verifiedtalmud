import VerifiedTalmud.Catalog

/-!
SOURCE: Kiddushin 78b:6. Rav Nahman transmits Rav Huna’s distinction between prior consultation and an existing marriage.
MODEL: In the specified marriage case model intervention i as either adverse prior advice or subsequent separation. Pending consultation q is actionable only before marriage m. No general inference about other marriages.
-/
namespace Talmud.AdviceAfterMarriage
open Catalog

def test (v w : Person) (q m i : Prop) := v=«rav-nachman-b-yaakov» ∧ w=«rav-huna» ∧ ((i ↔ q ∧ ¬m))

theorem criterion (q m : Prop) :
    test «rav-nachman-b-yaakov» «rav-huna» q m True ∧ test «rav-nachman-b-yaakov» «rav-huna» q (¬m) False ↔ q ∧ ¬m := by
  simp [test,«rav-nachman-b-yaakov»,«rav-huna»] at * <;> grind

theorem boundary (m i : Prop) :
    test «rav-nachman-b-yaakov» «rav-huna» True m i ∧ test «rav-nachman-b-yaakov» «rav-huna» False m i ↔ m ∧ ¬i := by
  simp [test,«rav-nachman-b-yaakov»,«rav-huna»] at * <;> grind

end Talmud.AdviceAfterMarriage

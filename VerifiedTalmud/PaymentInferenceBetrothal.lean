import VerifiedTalmud.Catalog

/-!
SOURCE: Gittin 73b:3. Rav Nahman reports a reading under which payment displaces concern for betrothal, opposed by Rabbi Yose son of Rabbi Yehuda.
MODEL: Model only the stated concern from observed relations, with or without subsequent payment. Absence of this evidence supplies no conclusion about actual marital status.
-/
namespace Talmud.PaymentInferenceBetrothal
open Catalog

def test (v : Person) (o p : Prop) := o ∧ (v=«rav-nachman-b-yaakov» ∧ ¬p ∨ v=«rabbi-yose-b-yehudah»)

theorem criterion (o p : Prop) :
    test «rabbi-yose-b-yehudah» o p ∧ ¬test «rav-nachman-b-yaakov» o p ↔ o ∧ p := by
  simp [test,«rav-nachman-b-yaakov»,«rabbi-yose-b-yehudah»] at * <;> grind

theorem boundary (o p : Prop) :
    (test «rav-nachman-b-yaakov» o p ↔ test «rav-nachman-b-yaakov» o (¬p)) ↔ ¬test «rabbi-yose-b-yehudah» o p := by
  simp [test,«rav-nachman-b-yaakov»,«rabbi-yose-b-yehudah»] at * <;> grind

end Talmud.PaymentInferenceBetrothal

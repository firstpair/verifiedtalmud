import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Yevamot 10:6:6. The ruling transmitted from Rav Yehuda following Rabbi Shimon faces an apparent counterexample explained by habitual visits.
MODEL: Test whether a reported separation forces an alternative rule given that regular visits independently suffice in the explanation.
-/
namespace Talmud.FrequentVisitCountercase
open Catalog

def test (v w : Person) (r s a : Prop) := v=«rav-yehudah-b-yechezkel» ∧ w=«shimon-bar-yochai» ∧ ((s → r ∨ a))

theorem criterion (r s : Prop) :
    test «rav-yehudah-b-yechezkel» «shimon-bar-yochai» r s True ∧ ¬test «rav-yehudah-b-yechezkel» «shimon-bar-yochai» r s False ↔ s ∧ ¬r := by
  simp [test,«rav-yehudah-b-yechezkel»,«shimon-bar-yochai»] at * <;> grind

theorem boundary (r a : Prop) :
    test «rav-yehudah-b-yechezkel» «shimon-bar-yochai» r True a ∧ test «rav-yehudah-b-yechezkel» «shimon-bar-yochai» r True (¬a) ↔ r := by
  simp [test,«rav-yehudah-b-yechezkel»,«shimon-bar-yochai»] at * <;> grind

end Talmud.FrequentVisitCountercase

import VerifiedTalmud.Catalog

/-!
SOURCE: Arakhin 28a:12. Rabbi Yehuda and Rabbi Shimon distinguish priestly and Levitical dedication.
MODEL: Compare the two groups under the common ownership restriction. Use a separate indicator for neither group by allowing both flags false.
-/
namespace Talmud.LeviteDedicationScope
open Catalog

def test (v : Person) (o p l : Prop) := o ∧ ¬p ∧ (v=«rabbi-yehudah-b-ilai» ∧ ¬l ∨ v=«shimon-bar-yochai»)

theorem criterion (o p l : Prop) :
    test «shimon-bar-yochai» o p l ∧ ¬test «rabbi-yehudah-b-ilai» o p l ↔ o ∧ ¬p ∧ l := by
  simp [test,«rabbi-yehudah-b-ilai»,«shimon-bar-yochai»] at * <;> grind

theorem boundary (o p l : Prop) (q : test «rabbi-yehudah-b-ilai» o p l) :
    test «shimon-bar-yochai» o p l ∧ test «shimon-bar-yochai» o p (¬l) ∧ ¬test «rabbi-yehudah-b-ilai» o p (¬l) := by
  simp [test,«rabbi-yehudah-b-ilai»,«shimon-bar-yochai»] at * <;> grind

end Talmud.LeviteDedicationScope

import VerifiedTalmud.Catalog

/-!
SOURCE: Gittin 48a:11-13. Rav Nahman bar Yitzhak defends Rabbi Yehuda and Rabbi Shimon by appealing to potential inheritance.
MODEL: Compare classification through an actual new inheritance with the proposed textual exclusion based on eligibility to become ancestral property. Permit either rationale to exclude purchase status.
-/
namespace Talmud.InheritancePotentialRoute
open Catalog

def test (v w z : Person) (a p : Prop) := v=«rav-nahman-b-yitzhak» ∧ w=«rabbi-yehudah-b-ilai» ∧ z=«shimon-bar-yochai» ∧ (a ∨ p)

theorem criterion (a p : Prop) :
    (test «rav-nahman-b-yitzhak» «rabbi-yehudah-b-ilai» «shimon-bar-yochai» a p ∧ test «rav-nahman-b-yitzhak» «rabbi-yehudah-b-ilai» «shimon-bar-yochai» (¬a) p) ↔ p := by
  simp [test,«rav-nahman-b-yitzhak»,«rabbi-yehudah-b-ilai»,«shimon-bar-yochai»] at * <;> grind

theorem boundary (a p : Prop) (h : test «rav-nahman-b-yitzhak» «rabbi-yehudah-b-ilai» «shimon-bar-yochai» a p) :
    (¬test «rav-nahman-b-yitzhak» «rabbi-yehudah-b-ilai» «shimon-bar-yochai» a False ↔ ¬a ∧ p) ∧ (¬a → p) := by
  simp [test,«rav-nahman-b-yitzhak»,«rabbi-yehudah-b-ilai»,«shimon-bar-yochai»] at * <;> grind

end Talmud.InheritancePotentialRoute

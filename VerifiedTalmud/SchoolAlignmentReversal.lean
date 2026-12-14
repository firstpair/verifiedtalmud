import VerifiedTalmud.Catalog

/-!
SOURCE: Shabbat 143a:3-6. Rav Nahman reverses the schools’ assignment by matching them with Rabbi Yehuda and Rabbi Shimon.
MODEL: Model direct removal only, using y and s for permission according to the two named views. Match the first and second schools in that order. Compare to the printed permission and restriction.
-/
namespace Talmud.SchoolAlignmentReversal
open Catalog

def test (v w z : Person) (y s a b : Prop) := v=«rav-nachman-b-yaakov» ∧ w=«rabbi-yehudah-b-ilai» ∧ z=«shimon-bar-yochai» ∧ (a ↔ y) ∧ (b ↔ s)

theorem criterion (y s a b : Prop) (h : test «rav-nachman-b-yaakov» «rabbi-yehudah-b-ilai» «shimon-bar-yochai» y s a b) :
    (test «rav-nachman-b-yaakov» «rabbi-yehudah-b-ilai» «shimon-bar-yochai» y s b a ↔ (y ↔ s)) := by
  simp [test,«rav-nachman-b-yaakov»,«rabbi-yehudah-b-ilai»,«shimon-bar-yochai»] at * <;> grind

theorem boundary (a b : Prop) (h : test «rav-nachman-b-yaakov» «rabbi-yehudah-b-ilai» «shimon-bar-yochai» False True a b) :
    ¬test «rav-nachman-b-yaakov» «rabbi-yehudah-b-ilai» «shimon-bar-yochai» False True True False ∧ (test «rav-nachman-b-yaakov» «rabbi-yehudah-b-ilai» «shimon-bar-yochai» True False b a) ∧ (b ∧ ¬a) := by
  simp [test,«rav-nachman-b-yaakov»,«rabbi-yehudah-b-ilai»,«shimon-bar-yochai»] at * <;> grind

end Talmud.SchoolAlignmentReversal

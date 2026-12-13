import VerifiedTalmud.Catalog

/-!
SOURCE: Menachot 29a:16-17. Rav Yehuda reports Rav’s four-sided parchment condition even where both passages are present.
MODEL: Assume a complete text and measure the positive clear margin on each side.
-/
namespace Talmud.LetterMarginCondition
open Catalog

def test (v w : Person) (a b c d : Nat) := v=«rav» ∧ w=«rav-yehudah-b-yechezkel» ∧ (0<a ∧ 0<b ∧ 0<c ∧ 0<d)

theorem criterion (a b c d k : Nat) (_h : test «rav» «rav-yehudah-b-yechezkel» a b c d) :
    test «rav» «rav-yehudah-b-yechezkel» (a-k) (b-k) (c-k) (d-k) ↔ k<a ∧ k<b ∧ k<c ∧ k<d := by
  simp [test,«rav»,«rav-yehudah-b-yechezkel»] at * <;> grind

theorem boundary (a b c d : Nat) :
    ¬test «rav» «rav-yehudah-b-yechezkel» a b c d ∧ test «rav» «rav-yehudah-b-yechezkel» (a+1) b c d ↔ a=0 ∧ 0<b ∧ 0<c ∧ 0<d := by
  simp [test,«rav»,«rav-yehudah-b-yechezkel»] at * <;> grind

end Talmud.LetterMarginCondition

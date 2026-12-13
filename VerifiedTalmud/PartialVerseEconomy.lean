import VerifiedTalmud.Catalog

/-!
SOURCE: Chullin 128b:8-10. Rav Yehuda transmits two uses of the verse from Rav and the answer appeals to the longer construction.
MODEL: Formalize the objection as a shortage of independent interpretive grounds. Count one available ground for the shorter reading and one additional ground for the full expression. Charge one ground per independent inference and keep the alternative transmission open.
-/
namespace Talmud.PartialVerseEconomy
open Catalog

def test (v w : Person) (l n : Nat) := v=«rav-yehudah-b-yechezkel» ∧ w=«rav» ∧ (l≤1 ∧ n≤1+l)

theorem criterion (l n : Nat) :
    (test «rav-yehudah-b-yechezkel» «rav» l n ∧ ¬test «rav-yehudah-b-yechezkel» «rav» 0 n) ↔ l=1 ∧ n=2 := by
  simp [test,«rav-yehudah-b-yechezkel»,«rav»] at * <;> grind

theorem boundary (l n k : Nat) (h : test «rav-yehudah-b-yechezkel» «rav» l n) :
    test «rav-yehudah-b-yechezkel» «rav» l (n+k) ↔ k≤1+l-n := by
  simp [test,«rav-yehudah-b-yechezkel»,«rav»] at * <;> grind

end Talmud.PartialVerseEconomy

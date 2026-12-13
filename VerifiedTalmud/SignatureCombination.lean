import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Gittin 9:7:4. Rabbi Abba cites Rav Yehuda for validation from either witnesses or judges. The passage proposes a mixed pair as well.
MODEL: Model two adequate signatures of either class or a mixed pair. Require distinct signers.
-/
namespace Talmud.SignatureCombination
open Catalog

def test (v : Person) (teacher : Person) (witness judge : Nat) (mixed : Prop) := v=«rabbi-abba» ∧ teacher=«rav-yehudah-b-yechezkel» ∧ (2≤witness ∨ 2≤judge ∨ mixed ∧ 0<witness ∧ 0<judge)

theorem criterion (w j : Nat) :
    test «rabbi-abba» «rav-yehudah-b-yechezkel» w j True ↔ 2≤w+j := by
  simp [test,«rabbi-abba»,«rav-yehudah-b-yechezkel»] at * <;> grind

theorem boundary (w j : Nat) :
    test «rabbi-abba» «rav-yehudah-b-yechezkel» w j True ∧ ¬test «rabbi-abba» «rav-yehudah-b-yechezkel» w j False ↔ w=1 ∧ j=1 := by
  simp [test,«rabbi-abba»,«rav-yehudah-b-yechezkel»] at * <;> grind

end Talmud.SignatureCombination

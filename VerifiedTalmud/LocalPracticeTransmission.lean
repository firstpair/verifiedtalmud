import VerifiedTalmud.Catalog

/-!
SOURCE: Chullin 57a:7. Rav Huna appeals to local practice when Rav Yehuda’s contrary report from Pumbedita is presented.
MODEL: Compare the reported permissive and restrictive rulings under the hypothesis that a single rule governs identical local contexts. Variables p and q record the two rulings and c identifies contexts as governed by the same practice.
-/
namespace Talmud.LocalPracticeTransmission
open Catalog

def test (v w : Person) (p q c : Prop) := v=«rav-huna» ∧ w=«rav-yehudah-b-yechezkel» ∧ (c → (p ↔ q))

theorem criterion (c : Prop) :
    test «rav-huna» «rav-yehudah-b-yechezkel» True False c ↔ ¬c := by
  simp [test,«rav-huna»,«rav-yehudah-b-yechezkel»] at * <;> grind

theorem boundary (p q : Prop) :
    test «rav-huna» «rav-yehudah-b-yechezkel» p q True ∧ test «rav-huna» «rav-yehudah-b-yechezkel» p q False ↔ (p ↔ q) := by
  simp [test,«rav-huna»,«rav-yehudah-b-yechezkel»] at * <;> grind

end Talmud.LocalPracticeTransmission

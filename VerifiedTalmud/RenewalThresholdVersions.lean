import VerifiedTalmud.Catalog

/-!
SOURCE: Sanhedrin 97b:3. The scroll account sent to Rav Yosef states seven thousand years and Rav Aha son of Rava transmits five thousand.
MODEL: Compare the two lower bounds after the same origin. Treat n as whole years elapsed from the reported 4291 mark and count a threshold as reached at completion of the stated number of years. This is textual arithmetic and not a prediction.
-/
namespace Talmud.RenewalThresholdVersions
open Catalog

def test (v : Person) (n : Nat) := v=«rav-yosef-b-chiyya» ∧ 7000≤4291+n ∨ v=«rav-aha-b-rava» ∧ 5000≤4291+n

theorem criterion (n : Nat) :
    test «rav-aha-b-rava» n ∧ ¬test «rav-yosef-b-chiyya» n ↔ 709≤n ∧ n<2709 := by
  simp [test,«rav-yosef-b-chiyya»,«rav-aha-b-rava»] at * <;> grind

theorem boundary (n : Nat) :
    test «rav-yosef-b-chiyya» (n+2000) ↔ test «rav-aha-b-rava» n := by
  simp [test,«rav-yosef-b-chiyya»,«rav-aha-b-rava»] at * <;> grind

end Talmud.RenewalThresholdVersions

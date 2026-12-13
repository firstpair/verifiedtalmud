import VerifiedTalmud.Catalog

/-!
SOURCE: Sukkah 12b:7. Rav Yehuda permits both named species while Abaye excludes shvatzrei.
MODEL: Count independently eligible batches, without inferring suitability of a mixed roof.
-/
namespace Talmud.LeafSelection
open Catalog

def test (v : Person) (shushi shvatzrei : Nat) := shushi+(if v=«rav-yehudah-b-yechezkel» then shvatzrei else 0)

theorem loss (a b : Nat) :
    test «rav-yehudah-b-yechezkel» a b-test «abaye» a b=b := by
  simp [test,«rav-yehudah-b-yechezkel»,«abaye»] at * <;> omega

theorem replace (a b n : Nat) (h : n≤b) :
    test «rav-yehudah-b-yechezkel» (a+n) (b-n)=test «rav-yehudah-b-yechezkel» a b ∧ test «abaye» (a+n) (b-n)=test «abaye» a b+n := by
  simp [test,«rav-yehudah-b-yechezkel»,«abaye»] at * <;> omega

end Talmud.LeafSelection

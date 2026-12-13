import VerifiedTalmud.Catalog

/-!
SOURCE: Shabbat 96b:15-18. The hidden scroll’s unidentified exception cannot be the labor each reading attributes to the gatherer. Rav Yehuda reports carrying, Rav Aḥa gathering.
MODEL: Encode carrying and gathering as two distinct reserved indices among thirty-nine. Compare compatibility with each report separately.
-/
namespace Talmud.LaborExclusion
open Catalog

def test (v : Person) (exception : Nat) := exception<39 ∧ exception≠(if v=«rav-yehudah-b-yechezkel» then 0 else 1)

theorem shared (i : Nat) :
    (test «rav-yehudah-b-yechezkel» i ∧ test «rav-aha-b-yaakov» i) ↔ 2≤i ∧ i<39 := by
  simp [test,«rav-yehudah-b-yechezkel»,«rav-aha-b-yaakov»] at * <;> omega

theorem split (i : Nat) :
    (test «rav-yehudah-b-yechezkel» i ∧ ¬test «rav-aha-b-yaakov» i) ↔ i=1 := by
  simp [test,«rav-yehudah-b-yechezkel»,«rav-aha-b-yaakov»] at * <;> omega

end Talmud.LaborExclusion

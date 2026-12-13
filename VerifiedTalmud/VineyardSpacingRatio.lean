import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Batra 83a:3-6. The discussion transfers the half-distance ratio from Rav Yosef’s analysis to Rav Nahman’s.
MODEL: Use the sparse and dense boundary values as pairs without deciding admissibility at equality. The sixteen-cubit comparison is the interpretive value of the Rabbis’ upper bound.
-/
namespace Talmud.VineyardSpacingRatio
open Catalog

def test (v : Person) (l u : Nat) := 2*l=u ∧ (v=«rav-yosef-b-chiyya» ∧ u=8 ∨ v=«rav-nachman-b-yaakov» ∧ u=16)

theorem criterion (l u p q : Nat) (h : test «rav-yosef-b-chiyya» l u) (k : test «rav-nachman-b-yaakov» p q) :
    p=u ∧ q-p=2*(u-l) := by
  simp [test,«rav-yosef-b-chiyya»,«rav-nachman-b-yaakov»] at * <;> grind

theorem boundary (l u p q z : Nat) (h : test «rav-yosef-b-chiyya» l u) (k : test «rav-nachman-b-yaakov» p q) :
    (l≤z ∧ z≤u ∧ p≤z ∧ z≤q) ↔ z=8 := by
  simp [test,«rav-yosef-b-chiyya»,«rav-nachman-b-yaakov»] at * <;> grind

end Talmud.VineyardSpacingRatio

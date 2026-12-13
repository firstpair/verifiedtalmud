import VerifiedTalmud.Catalog

/-!
SOURCE: Sanhedrin 22b:1-2. Rav Yehuda’s two descriptions of his son’s mother are reconciled by distinguishing anger from responsiveness.
MODEL: Model an initial episode and a subsequent reconciliation rather than simultaneous evaluation.
-/
namespace Talmud.ContrastingDescriptions
open Catalog

def test (v : Person) (x y : Nat) := v=«rav-yehudah-b-yechezkel» ∧ (x<y)

theorem criterion (x y : Nat) (h : test «rav-yehudah-b-yechezkel» x y) :
    ¬test «rav-yehudah-b-yechezkel» y x ∧ 1≤y-x := by
  simp [test] at * <;> grind

theorem boundary (x y k : Nat) (h : test «rav-yehudah-b-yechezkel» x y) :
    test «rav-yehudah-b-yechezkel» (x+k) y ↔ k<y-x := by
  simp [test] at * <;> grind

end Talmud.ContrastingDescriptions

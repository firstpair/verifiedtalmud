import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Sanhedrin 1:1:1. Rabbi Meir assigns three judges to defamation and the Sages twenty-three in view of potential capital issues.
MODEL: Compare availability of distinct judges for this one case, assuming no other impediment.
-/
namespace Talmud.DefamationPanelEscalation
open Catalog

def test (v : Person) (n : Nat) := v=«rabbi-meir» ∧ (3≤n)

theorem criterion (n : Nat) :
    test «rabbi-meir» n ∧ ¬(23≤n) ↔ n≤22 ∧ 3≤n := by
  simp [test] at * <;> grind

theorem boundary (n k : Nat) (h : test «rabbi-meir» n) (_q : n<23) :
    (23≤n+k ↔ 23-n≤k) ∧ 23-n≤20 := by
  simp [test] at * <;> grind

end Talmud.DefamationPanelEscalation

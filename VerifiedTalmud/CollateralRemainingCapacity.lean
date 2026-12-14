import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Metzia 104a:12. Rabbi Yehoshua ben Korha caps collateral at the debt.
MODEL: Take total valuation in natural units. Compare adding collateral and repaying principal against the newly outstanding debt.
-/
namespace Talmud.CollateralRemainingCapacity
open Catalog

def test (v : Person) (d c : Nat) := v=«rabbi-yehoshua-b-korha» ∧ (c≤d)

theorem criterion (d c k : Nat) (h : test «rabbi-yehoshua-b-korha» d c) :
    test «rabbi-yehoshua-b-korha» d (c+k) ↔ k≤d-c := by
  simp [test] at * <;> grind

theorem boundary (d c r k : Nat) (h : test «rabbi-yehoshua-b-korha» d c) (p : r≤d) :
    test «rabbi-yehoshua-b-korha» (d-r) (c+k) ↔ r+k≤d-c := by
  simp [test] at * <;> grind

end Talmud.CollateralRemainingCapacity

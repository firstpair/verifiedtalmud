import VerifiedTalmud.Catalog

/-!
SOURCE: Taanit 18b:14. The Mishnah contrasts the initial-rain fast schedule with immediate alerts for changed crops or a forty-day interruption.
MODEL: Model the two listed urgent triggers alone. Count completed days since rain and hold crop condition fixed.
-/
namespace Talmud.DroughtAlertDeadline
open Catalog

def test (c : Prop) (d : Nat) := c ∨ 40≤d

theorem criterion (c : Prop) (d n : Nat) (h : ¬test c d) :
    test c (d+n) ↔ 40-d≤n := by
  simp [test] at * <;> grind

theorem boundary (c : Prop) (d n : Nat) (h : ¬test c d) :
    test c (d+n+1) ∧ ¬test c (d+n) ↔ d+n=39 := by
  simp [test] at * <;> grind

end Talmud.DroughtAlertDeadline

import VerifiedTalmud.Catalog

/-!
SOURCE: Shabbat 56a:1-2. Samuel’s annual circuit contrasts with the stationary judging attributed to his sons.
MODEL: Use the three named stops as a necessary coverage test. Failing this test is not a finding of corruption.
-/
namespace Talmud.SamuelCircuitComparison
open Catalog

def test (v : Person) (b g m : Nat) := v=«samuel-(prophet)» ∧ (0<b ∧ 0<g ∧ 0<m)

theorem criterion (b g m : Nat) (h : test «samuel-(prophet)» b g m) :
    3≤b+g+m ∧ (b+g+m=3 ↔ b=g ∧ g=m ∧ m=1) := by
  simp [test] at * <;> grind

theorem boundary (b g m : Nat) (h : b+g+m=3) :
    ¬test «samuel-(prophet)» b g m ↔ 2≤b ∨ 2≤g ∨ 2≤m := by
  simp [test] at * <;> grind

end Talmud.SamuelCircuitComparison

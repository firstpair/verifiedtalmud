import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Sanhedrin 1:1:4. Rabbi reads a plural for two and adds one to avoid an even panel.
MODEL: Test arbitrary odd panels at least as large as the plural, treating the addition as minimal.
-/
namespace Talmud.JudicialPluralAdjustment
open Catalog

def test (v : Person) (n : Nat) := v=«rabi» ∧ (2≤n ∧ n%2=1)

theorem criterion (n : Nat) (h : test «rabi» n) :
    3≤n ∧ (¬test «rabi» (n-2) ↔ n=3) := by
  simp [test] at * <;> omega

theorem boundary (n : Nat) (h : test «rabi» n) :
    ¬test «rabi» (n+1) ∧ test «rabi» (n+2) := by
  simp [test] at * <;> omega

end Talmud.JudicialPluralAdjustment

import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Orlah 1:3:5. Rabbi’s cited ages distinguish vines at five, figs at six and olives at seven.
MODEL: Use completed years to compare reported age marks only. No inference about actual fruit production.
-/
namespace Talmud.SpeciesGrowthComparison
open Catalog

def test (v : Person) (age threshold : Nat) := v=«rabi» ∧ threshold≤age ∧ 5≤threshold ∧ threshold≤7

theorem criterion (a : Nat) :
    test «rabi» a 5 ∧ test «rabi» a 6 ∧ ¬test «rabi» a 7 ↔ a=6 := by
  simp [test] at * <;> grind

theorem boundary (a k : Nat) (_h : test «rabi» a 5) :
    test «rabi» (a+k) 7 ↔ 7-a≤k := by
  simp [test] at * <;> grind

end Talmud.SpeciesGrowthComparison

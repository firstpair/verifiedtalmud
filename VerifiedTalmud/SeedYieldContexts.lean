import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Metzia 105b:10. Yoḥanan uses four seah per kor area and Ammi eight. The elder distinguishes fertility in their respective periods.
MODEL: Use whole areas and seed measures under a proportional extension within each soil context.
-/
namespace Talmud.SeedYieldContexts
open Catalog

def test (v : Person) (area crop : Nat) := v=«rabbi-yochanan-b-napacha» ∧ 4*area≤crop ∨ v=«rabbi-ammi» ∧ 8*area≤crop

theorem criterion (a c : Nat) :
    test «rabbi-yochanan-b-napacha» a c ∧ ¬test «rabbi-ammi» a c ↔ 4*a≤c ∧ c<8*a := by
  simp [test,«rabbi-yochanan-b-napacha»,«rabbi-ammi»] at * <;> grind

theorem boundary (a c : Nat) :
    test «rabbi-ammi» a (2*c) ↔ test «rabbi-yochanan-b-napacha» a c := by
  simp [test,«rabbi-yochanan-b-napacha»,«rabbi-ammi»] at * <;> grind

end Talmud.SeedYieldContexts

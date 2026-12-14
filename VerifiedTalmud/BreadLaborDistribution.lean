import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Berakhot 9:1:33. Ben Zoma contrasts Adam’s bread production with receiving bread already prepared.
MODEL: Treat the fourteen listed tasks as distinct. Count personal and delegated tasks without duplication and use a hypothetical equal capacity per helper.
-/
namespace Talmud.BreadLaborDistribution
open Catalog

def test (v : Person) (p d : Nat) := v=«shimon-b-zoma» ∧ (p+d=14)

theorem criterion (p d : Nat) (h : test «shimon-b-zoma» p d) :
    (p<d ↔ p≤6) ∧ (p=d ↔ d=7) := by
  simp [test] at * <;> grind

theorem boundary (p d a b : Nat) (h : test «shimon-b-zoma» p d) (r : a+b=d) (s : p=0) :
    (7≤a ∨ 7≤b) ∧ (a≤7 ∧ b≤7 → a=b) := by
  simp [test] at * <;> grind

end Talmud.BreadLaborDistribution

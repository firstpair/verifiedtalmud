import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Sheviit 2:4:5. A thirty-day planting lead counts as a year while Rabbi Yoḥanan’s report explains the separate Shevat boundary for fruit.
MODEL: Suppose the remaining annual count has elapsed and use day numbers of the relevant Shevat. Test both conditions jointly.
-/
namespace Talmud.YearCreditFruitDate
open Catalog

def test (v : Person) (l d : Nat) := v=«rabbi-yochanan-b-napacha» ∧ (30≤l ∧ 15≤d)

theorem criterion (l d : Nat) (h : 30≤l) :
    ¬test «rabbi-yochanan-b-napacha» l d ↔ d<15 := by
  simp [test] at * <;> grind

theorem boundary (l d j k : Nat) :
    test «rabbi-yochanan-b-napacha» (l+j) (d+k) ↔ 30-l≤j ∧ 15-d≤k := by
  simp [test] at * <;> grind

end Talmud.YearCreditFruitDate

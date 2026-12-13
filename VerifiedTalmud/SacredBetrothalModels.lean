import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Kiddushin 2:7:3. Meir reasons from animal tithe and Yehuda from the firstling.
MODEL: Test how the opposite prototype verdicts control transfer to a common target. Assume all other betrothal requirements satisfied.
-/
namespace Talmud.SacredBetrothalModels
open Catalog

def test (v : Person) (tithe firstling : Prop) := v=«rabbi-meir» ∧ tithe ∨ v=«rabbi-yehudah-b-ilai» ∧ firstling

theorem criterion (t f : Prop) :
    test «rabbi-yehudah-b-ilai» t f ∧ ¬test «rabbi-meir» t f ↔ ¬t ∧ f := by
  simp [test,«rabbi-meir»,«rabbi-yehudah-b-ilai»] at * <;> grind

theorem boundary (t f : Prop) :
    (test «rabbi-meir» t f ↔ test «rabbi-yehudah-b-ilai» t f) ↔ (t ↔ f) := by
  simp [test,«rabbi-meir»,«rabbi-yehudah-b-ilai»] at * <;> grind

end Talmud.SacredBetrothalModels

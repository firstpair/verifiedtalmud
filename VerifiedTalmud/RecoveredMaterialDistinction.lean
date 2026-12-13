import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Orlah 3:2:4. The comparison of sackcloth and hair competes with distinctions by place or nazir status. The firstborn donkey tests the latter two.
MODEL: For each report ask whether its proposed contrast is available in the example. Availability alone is not sufficiency.
-/
namespace Talmud.RecoveredMaterialDistinction
open Catalog

def test (v : Person) (m p n : Prop) := v=«rabbi-yochanan-b-napacha» ∧ m ∨ v=«rabbi-shimon-b-lakish» ∧ p ∨ v=«rabbi-yose-b-chanina» ∧ n

theorem criterion (m p n : Prop) (h : test «rabbi-yochanan-b-napacha» m p n ∨ test «rabbi-shimon-b-lakish» m p n ∨ test «rabbi-yose-b-chanina» m p n) (q : ¬p) (r : ¬n) :
    m ∧ test «rabbi-yochanan-b-napacha» m p n := by
  simp [test,«rabbi-yochanan-b-napacha»,«rabbi-shimon-b-lakish»,«rabbi-yose-b-chanina»] at * <;> grind

theorem boundary (m p n : Prop) :
    test «rabbi-yochanan-b-napacha» m p n ∧ ¬(test «rabbi-shimon-b-lakish» m p n ∨ test «rabbi-yose-b-chanina» m p n) ↔ m ∧ ¬p ∧ ¬n := by
  simp [test,«rabbi-yochanan-b-napacha»,«rabbi-shimon-b-lakish»,«rabbi-yose-b-chanina»] at * <;> grind

end Talmud.RecoveredMaterialDistinction

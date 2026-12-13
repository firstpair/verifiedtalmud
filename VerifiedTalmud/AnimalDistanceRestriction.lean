import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Berakhot 3:5:8. Rabbi Yose bar Hanina gives four cubits. The following statement restricts the relevant material to soft donkey droppings.
MODEL: The exemption flag stands for falling outside the first qualification. Compare only its effect on the stated general distance.
-/
namespace Talmud.AnimalDistanceRestriction
open Catalog

def test (v : Person) (s : Prop) (d : Nat) := v=«rabbi-yose-b-chanina» ∧ (4≤d ∨ s)

theorem criterion (d : Nat) :
    ¬test «rabbi-yose-b-chanina» False d ∧ test «rabbi-yose-b-chanina» True d ↔ d<4 := by
  simp [test] at * <;> grind

theorem boundary (d k : Nat) (_h : d<4) :
    test «rabbi-yose-b-chanina» False (d+k) ↔ 4-d≤k := by
  simp [test] at * <;> grind

end Talmud.AnimalDistanceRestriction

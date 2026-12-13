import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Eruvin 3:5:4. Rav and Ulla bar Yishmael differ over mutual dependence of portions while Rav concedes prior division for a barrel.
MODEL: Represent the proposed travel consequence for one portion by its owner’s limit alone or both partners’ limits. Assume aligned distances in one direction.
-/
namespace Talmud.JointAnimalTravel
open Catalog

def test (v : Person) (b : Prop) (x y d : Nat) := d≤x ∧ (v=«ulla-bar-yishmael» ∨ v=«rav» ∧ (b ∨ d≤y))

theorem criterion (x y d : Nat) :
    test «ulla-bar-yishmael» False x y d ∧ ¬test «rav» False x y d ↔ y<d ∧ d≤x := by
  simp [test,«rav»,«ulla-bar-yishmael»] at * <;> grind

theorem boundary (x y d : Nat) :
    test «rav» True x y d ↔ test «ulla-bar-yishmael» False x y d := by
  simp [test,«rav»,«ulla-bar-yishmael»] at * <;> grind

end Talmud.JointAnimalTravel

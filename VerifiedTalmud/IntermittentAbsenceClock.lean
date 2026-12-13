import VerifiedTalmud.Catalog

/-!
SOURCE: Gittin 76b:6-7. Rabbi Yohanan distinguishes a valid document from completion of thirty consecutive days away.
MODEL: Without seclusion, compare two stretches of absence separated by a visit. The predicate indicates effectiveness from either complete stretch and not invalidity of the document if both are short.
-/
namespace Talmud.IntermittentAbsenceClock
open Catalog

def test (v : Person) (x y : Nat) := v=«rabbi-yochanan-b-napacha» ∧ (30≤x ∨ 30≤y)

theorem criterion (x y : Nat) (q : ¬test «rabbi-yochanan-b-napacha» x y) :
    x+y≤58 ∧ (x+y=58 → x=29 ∧ y=29) := by
  simp [test] at * <;> grind

theorem boundary (x y k : Nat) (h : ¬test «rabbi-yochanan-b-napacha» x y) :
    test «rabbi-yochanan-b-napacha» x (y+k) ↔ 30-y≤k := by
  simp [test] at * <;> grind

end Talmud.IntermittentAbsenceClock

import VerifiedTalmud.Catalog

/-!
SOURCE: Berakhot 22b:15. Rabbi Meir restricts the Torah reading of the person in the case to three verses.
MODEL: Use verses read and additional verses proposed. Consider only this upper limit, not whether any particular reading is required.
-/
namespace Talmud.ThreeVerseAllowance
open Catalog

def test (v : Person) (x y : Nat) := v=«rabbi-meir» ∧ (x+y≤3)

theorem criterion (x y : Nat) (q : test «rabbi-meir» x y) :
    ¬test «rabbi-meir» x (y+1) ↔ y=3-x := by
  simp [test] at * <;> grind

theorem boundary (x y a b : Nat) (q : test «rabbi-meir» x y) (h : ¬test «rabbi-meir» a b) (k : a≤x) :
    y<b ∧ x-a<b-y := by
  simp [test] at * <;> grind

end Talmud.ThreeVerseAllowance

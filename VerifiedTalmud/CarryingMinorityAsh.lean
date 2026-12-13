import VerifiedTalmud.Catalog

/-!
SOURCE: Bekhorot 23a:3-4. Rabbi Yose son of Rabbi Hanina preserves impurity by carrying despite a majority of ordinary ash.
MODEL: Count positive parts of each ash. For the stated ordinary-majority case compare carrying with contact, excluding ties and giving no rule outside that case.
-/
namespace Talmud.CarryingMinorityAsh
open Catalog

def test (v : Person) (c : Prop) (x y : Nat) := v=«rabbi-yose-b-chanina» ∧ (0<x ∧ x<y ∧ c)

theorem criterion (x y : Nat) (q : test «rabbi-yose-b-chanina» True x y) :
    ¬test «rabbi-yose-b-chanina» False x y ∧ test «rabbi-yose-b-chanina» True x (y+x) := by
  simp [test] at * <;> grind

theorem boundary (x y k : Nat) (q : test «rabbi-yose-b-chanina» True x y) :
    test «rabbi-yose-b-chanina» True (x+k) y ↔ k<y-x := by
  simp [test] at * <;> grind

end Talmud.CarryingMinorityAsh

import VerifiedTalmud.Catalog

/-!
SOURCE: Chullin 92a:19-20. Abaye locates most of the Babylonian group in one synagogue.
MODEL: Read most as a strict majority of the fifteen in Babylonia. Partition the forty-five into the thirty in the Land and the two local groups.
-/
namespace Talmud.BabylonianRighteousMajority
open Catalog

def test (v : Person) (x y : Nat) := v=«abaye» ∧ (30+x+y=45 ∧ x>y)

theorem criterion (x : Nat) :
    test «abaye» x (15-x) ↔ 8≤x ∧ x≤15 := by
  simp [test] at * <;> grind

theorem boundary (x y : Nat) (q : test «abaye» x y) :
    x-y=2*(7-y)+1 ∧ x<30+y := by
  simp [test] at * <;> grind

end Talmud.BabylonianRighteousMajority

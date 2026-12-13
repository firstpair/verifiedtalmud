import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Challah 4:5:7. The three accounts distinguish independent participation, joining and nonparticipation at the two Passovers.
MODEL: Code maximum participation as two for independent, one for joining and zero for none.
-/
namespace Talmud.WomenPaschalParticipation
open Catalog

def test (v : Person) (x y : Nat) := v=«rabbi-meir» ∧ x=2 ∧ y=1 ∨ v=«rabbi-yose-b-chalafta» ∧ x=2 ∧ y=2 ∨ v=«rabbi-shimon-b-elazar» ∧ x=1 ∧ y=0

theorem criterion (x y : Nat) (q : test «rabbi-meir» x y ∨ test «rabbi-yose-b-chalafta» x y ∨ test «rabbi-shimon-b-elazar» x y) :
    y≤x ∧ x≤y+1 ∧ (x=y ↔ test «rabbi-yose-b-chalafta» x y) := by
  simp [test,«rabbi-meir»,«rabbi-yose-b-chalafta»,«rabbi-shimon-b-elazar»] at * <;> grind

theorem boundary (x y : Nat) (q : test «rabbi-meir» x y ∨ test «rabbi-yose-b-chalafta» x y ∨ test «rabbi-shimon-b-elazar» x y) :
    (x=2 ↔ 0<y) ∧ (test «rabbi-meir» x y ↔ x+y=3) := by
  simp [test,«rabbi-meir»,«rabbi-yose-b-chalafta»,«rabbi-shimon-b-elazar»] at * <;> grind

end Talmud.WomenPaschalParticipation

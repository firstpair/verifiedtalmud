import VerifiedTalmud.Catalog

/-!
SOURCE: Berakhot 44a:11-12. Grain and tree-fruit formulas have distinct openings and one abridged closing.
MODEL: Count separate eating occasions governed by the respective reports. Do not apply the fruit opening to grain.
-/
namespace Talmud.GrainAndFruitClosings
open Catalog

def test (v w : Person) (g f a n : Nat) := v=«rabbi-yaakov-b-idi» ∧ w=«rabbi-yehoshua-b-levi» ∧ (a=g+f ∧ n=a)

theorem criterion (g f a n : Nat) (h : test «rabbi-yaakov-b-idi» «rabbi-yehoshua-b-levi» g f a n) :
    n=g ↔ f=0 := by
  simp [test,«rabbi-yaakov-b-idi»,«rabbi-yehoshua-b-levi»] at * <;> grind

theorem boundary (g f a n x : Nat) (h : test «rabbi-yaakov-b-idi» «rabbi-yehoshua-b-levi» g f a n) :
    test «rabbi-yaakov-b-idi» «rabbi-yehoshua-b-levi» x (a-x) a n ↔ x≤a := by
  simp [test,«rabbi-yaakov-b-idi»,«rabbi-yehoshua-b-levi»] at * <;> grind

end Talmud.GrainAndFruitClosings

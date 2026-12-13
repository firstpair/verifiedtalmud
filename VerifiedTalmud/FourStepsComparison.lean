import VerifiedTalmud.Catalog

/-!
SOURCE: Sotah 46b:14. Joshua ben Levi connects Pharaoh’s four steps with four hundred years in the narrative.
MODEL: Explore a hypothetical constant rate consistent with the figures, without attributing a general reward formula to the speaker.
-/
namespace Talmud.FourStepsComparison
open Catalog

def test (v : Person) (rate : Nat) := v=«rabbi-yehoshua-b-levi» ∧ 4*rate=400

theorem criterion (r : Nat) (h : test «rabbi-yehoshua-b-levi» r) :
    r=100 ∧ 2*r=200 := by
  simp [test] at * <;> omega

theorem boundary (r : Nat) (h : test «rabbi-yehoshua-b-levi» r) :
    ∃ a b c d : Nat, a+b+c+d=400 ∧ a<r ∧ r<d := by
  exact ⟨99,100,100,101,by have x := (criterion r h).1; omega⟩

end Talmud.FourStepsComparison

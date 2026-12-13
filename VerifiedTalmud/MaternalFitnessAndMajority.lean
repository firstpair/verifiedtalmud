import VerifiedTalmud.Catalog

/-!
SOURCE: Bekhorot 23b:4-5. Rabbi Yohanan cites majority nullification despite the objection that the mass was never fit.
MODEL: Model two candidate grounds of exclusion, no initial fitness or a strict majority of other matter. The answer credits earlier fitness through the mother.
-/
namespace Talmud.MaternalFitnessAndMajority
open Catalog

def test (v : Person) (f : Prop) (x y : Nat) := v=«rabbi-yochanan-b-napacha» ∧ (¬f ∨ x<y)

theorem criterion (x y : Nat) :
    test «rabbi-yochanan-b-napacha» False x y ∧ ¬test «rabbi-yochanan-b-napacha» True x y ↔ y≤x := by
  simp [test] at * <;> grind

theorem boundary (x y k : Nat) (h : test «rabbi-yochanan-b-napacha» True x y) :
    test «rabbi-yochanan-b-napacha» True (x+k) y ↔ k<y-x := by
  simp [test] at * <;> omega

end Talmud.MaternalFitnessAndMajority

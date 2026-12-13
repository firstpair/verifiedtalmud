import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Eruvin 5:1:1-4. Rabbi Yohanan transmits the image of adding a limb to the town alongside the alignment of projecting walls and recessed houses.
MODEL: Use outward coordinates on one side. The new line covers the old boundary and a qualifying point, extending no farther than necessary.
-/
namespace Talmud.ProjectingTownLine
open Catalog

def test (v : Person) (b p x : Nat) := v=«rabbi-yochanan-b-napacha» ∧ (x=max b p)

theorem criterion (b p x q z : Nat) (h : test «rabbi-yochanan-b-napacha» b p x) (u : test «rabbi-yochanan-b-napacha» x q z) :
    test «rabbi-yochanan-b-napacha» b (max p q) z ∧ b≤z ∧ p≤z := by
  simp [test] at * <;> omega

theorem boundary (b p x : Nat) (h : test «rabbi-yochanan-b-napacha» b p x) :
    test «rabbi-yochanan-b-napacha» x p x ∧ (x=b ↔ p≤b) := by
  simp [test] at * <;> omega

end Talmud.ProjectingTownLine

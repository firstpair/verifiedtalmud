import VerifiedTalmud.Catalog

/-!
SOURCE: Eruvin 47b:8-11. The baraita assigned to Rabbi Yoḥanan ben Nuri grants two thousand cubits in every direction to the specified utensils within the boundary.
MODEL: Use a single axis and one fixed origin, excluding imported produce.
-/
namespace Talmud.UtensilRadius
open Catalog

def test (v : Person) (origin point : Nat) := v=«rabbi-yohanan-b-nuri» ∧ origin≤point+2000 ∧ point≤origin+2000

theorem diameter (o x y : Nat) (h : test «rabbi-yohanan-b-nuri» o x) (k : test «rabbi-yohanan-b-nuri» o y) :
    y≤x+4000 := by
  simp [test] at * <;> omega

theorem unique (o x : Nat) :
    (test «rabbi-yohanan-b-nuri» o x ∧ test «rabbi-yohanan-b-nuri» o (x+4000)) ↔ o=x+2000 := by
  simp [test] at * <;> omega

end Talmud.UtensilRadius

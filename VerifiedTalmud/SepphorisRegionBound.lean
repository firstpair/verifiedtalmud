import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Bikkurim 1:8:2. Rabbi Jonah places two outlying places inside the sixteen-mil region by direct measurement.
MODEL: Take sixteen as an inclusive direct-distance bound from Sepphoris. Assume the triangle inequality for the distance z between them. The distances are parameters, not a map reconstruction.
-/
namespace Talmud.SepphorisRegionBound
open Catalog

def test (v : Person) (x y z : Nat) := v=«rabbi-yonah» ∧ (x≤16 ∧ y≤16 ∧ z≤x+y)

theorem criterion (x y z : Nat) (q : test «rabbi-yonah» x y z) :
    z≤32 ∧ (z=32 → x=16 ∧ y=16) := by
  simp [test] at * <;> grind

theorem boundary (x y z : Nat) (q : test «rabbi-yonah» x y z) :
    (16-x)+(16-y)≤32-z ∧ (16<z → 0<x ∧ 0<y) := by
  simp [test] at * <;> grind

end Talmud.SepphorisRegionBound

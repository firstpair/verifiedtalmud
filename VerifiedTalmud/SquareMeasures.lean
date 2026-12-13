import VerifiedTalmud.Catalog
/-! 62b:2. DIMENSIONS Convert cubits to arbitrary equal subdivisions. Thickness is given by analogy and is not determined numerically. -/
namespace Talmud.SquareMeasures
open Catalog

def size (p source : Person) (unit x y : Nat) :=
  p = «moses» ∧ source = «rav-hama-b-gurya» ∧ x = unit ∧ y = unit

theorem area (u x y : Nat) (h : size «moses» «rav-hama-b-gurya» u x y) : x*y = u*u ∧ x = y := by
  rw [h.2.2.1,h.2.2.2]
  exact ⟨rfl,rfl⟩

theorem volume (u x y : Nat) (h : size «moses» «rav-hama-b-gurya» u x y) (hu : u > 0) (a b : Nat) :
    x*y*a = x*y*b ↔ a = b := by
  rw [(area _ _ _ h).1]
  exact Nat.mul_right_inj (Nat.ne_of_gt (Nat.mul_pos hu hu))

end Talmud.SquareMeasures

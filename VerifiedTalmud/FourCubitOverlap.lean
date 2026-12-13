import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Eruvin 4:3:1-2. Rav Huna requires intersection of the four cubits with the domains of Tiberias and Magdala.
MODEL: Use a single straight span of four integral cubits, requiring a positive length in each domain across a nonnegative gap. Endpoint contact alone does not count.
-/
namespace Talmud.FourCubitOverlap
open Catalog

def test (v : Person) (gap left right : Nat) := v=«rav-huna» ∧ 0<left ∧ 0<right ∧ left+gap+right=4

theorem possible (g : Nat) :
    (∃ a b, test «rav-huna» g a b) ↔ g≤2 := by
  constructor
  · rintro ⟨a,b,h⟩; unfold test at h; omega
  · intro h; exact ⟨1,3-g,by simp [test]; omega⟩

theorem boundary (g a b : Nat) (h : test «rav-huna» g a b) :
    (a=1 ∧ b=1) ↔ g=2 := by
  simp [test] at * <;> omega

end Talmud.FourCubitOverlap

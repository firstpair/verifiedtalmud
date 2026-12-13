import VerifiedTalmud.Catalog

namespace Talmud.DoubleBoundary
open Catalog
set_option autoImplicit false

/- A displacement of zero means retaining the town boundary.
   Encode the two directions by signed unit displacements. -/
def listed (p : Person) (a b : Int) :=
  p = «rabbi-yehudah-b-ilai» ∧ ((a = 1 ∧ b = -1) ∨ (a = -1 ∧ b = 1) ∨
    ((a = -1 ∨ a = 1) ∧ b = 0) ∨ (a = 0 ∧ (b = -1 ∨ b = 1)))

theorem classification (a b : Int) :
    listed «rabbi-yehudah-b-ilai» a b ↔ -1 ≤ a ∧ a ≤ 1 ∧ -1 ≤ b ∧ b ≤ 1 ∧ a ≠ b := by
  simp [listed]
  omega

theorem swapped (a b : Int) (h : listed «rabbi-yehudah-b-ilai» a b) :
    listed «rabbi-yehudah-b-ilai» b a ∧ (a+b = 0 ↔ (a ≠ 0 ∧ b ≠ 0)) := by
  rw [classification] at *
  omega

end Talmud.DoubleBoundary

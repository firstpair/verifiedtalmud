import VerifiedTalmud.Catalog

/-!
SOURCE: Sukkah 5a:3. Yose’s separation of domains and the Gemara’s answers about Moses and Elijah. The throne is extended to the boundary.
MODEL: Integral heights in the passage’s ten-handbreadth illustration. A grasp can reach past the subject’s own height.
-/
namespace Talmud.ThroneBoundary
open Catalog

def below (person : Person) (h : Nat) :=
  (person=«moses» ∨ person=«elijah») ∧ h<10

theorem contact (h reach : Nat) (a : below «moses» h) :
    h+reach≥10 ↔ 10-h≤reach ∧ 0<reach := by
  simp [below] at a; omega

theorem both (m e : Nat) :
    (below «moses» m ∧ below «elijah» e) ↔ max m e<10 := by
  simp [below] <;> omega

theorem smallest (r : Nat) :
    (∃ h, below «moses» h ∧ h+r≥10) ↔ r≥1 := by
  simp [below]
  constructor
  · rintro ⟨h,a,b⟩; omega
  · intro h; exact ⟨9,by omega,by omega⟩

end Talmud.ThroneBoundary

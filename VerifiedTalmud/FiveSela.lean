import VerifiedTalmud.Catalog
/-! 7b:15–19. DISPUTE Compare the payments from a purse of five, keeping the later enrichment case separate. -/
namespace Talmud.FiveSela
open Catalog

def payment (p : Person) (paid left : Nat) :=
  paid + left = 5 ∧ (if p = «rabbi-meir» then paid = 1 else paid = 5)

theorem residue (x y : Nat) : payment «rabbi-meir» x y ↔ x = 1 ∧ y = 4 := by
  simp [payment]; omega

theorem gap (x y z w : Nat) (p : Person) (hp : p ≠ «rabbi-meir»)
    (h : payment «rabbi-meir» x y) (k : payment p z w) : z = x + 4 ∧ w = 0 := by
  rw [residue] at h
  simp [payment,hp] at k
  omega

end Talmud.FiveSela

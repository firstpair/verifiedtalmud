import VerifiedTalmud.Catalog

namespace Talmud.DovecoteSpace
open Catalog

/- SOURCE: Jerusalem Talmud Bava Batra 2:5:1.
MODELING: Compare new construction only. The plain rule demands fifty cubits each way. For a centered rectangular plot, interpret Judah’s stated area of four bet kor as a numerical minimum. Keep area conversion explicit and do not equate area with flight radius. -/

def clearance (a b : Nat) := 50 ≤ a ∧ 50 ≤ b
def area (p : Person) (kor a b : Nat) := p = «rabbi-yehudah-b-ilai» ∧ 4*kor ≤ 4*(a*b)

theorem areaTest (k a b : Nat) :
    area «rabbi-yehudah-b-ilai» k a b ↔ k ≤ a*b := by
  simp [area]
  omega

theorem thin (k : Nat) :
    area «rabbi-yehudah-b-ilai» k 1 k ∧ ¬ clearance 1 k := by
  simp [areaTest,clearance]

theorem exactBound (k : Nat) :
    (∀ a b, clearance a b → area «rabbi-yehudah-b-ilai» k a b) ↔ k ≤ 2500 := by
  constructor
  · intro h
    exact (areaTest _ _ _).mp (h 50 50 ⟨by decide,by decide⟩)
  · intro h a b c
    exact (areaTest _ _ _).mpr (Nat.le_trans h (Nat.mul_le_mul c.1 c.2))

end Talmud.DovecoteSpace

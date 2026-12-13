import VerifiedTalmud.Catalog

namespace Talmud.CircularReach
open Catalog

/- SOURCE: Jerusalem Talmud Eruvin 4:7:1.
MODELING: Model two separate parts. Use integral distances along a route via a designated trunk, with each leg bounded by two thousand cubits. For the local boundary use nonnegative Cartesian offsets on level ground and compare squared Euclidean distance to an axis-aligned square. -/

def route (a b : Nat) := a≤2000 ∧ b≤2000
def contains (p : Option Person) (x y : Nat) :=
  (p=some «rabbi-hanina-b-antigonos» ∧ x*x+y*y≤2000*2000) ∨
  (p=none ∧ x≤2000 ∧ y≤2000)

theorem sharp (a b : Nat) (h : route a b) :
    a+b≤4000 ∧ (a+b=4000 ↔ a=2000 ∧ b=2000) := by
  unfold route at h
  omega

theorem containment (x y : Nat)
    (h : contains (some «rabbi-hanina-b-antigonos») x y) :
    contains none x y := by
  simp [contains] at *
  constructor
  · apply Classical.byContradiction
    intro hx
    have b := Nat.mul_le_mul (show 2001 ≤ x by omega) (show 2001 ≤ x by omega)
    omega
  · apply Classical.byContradiction
    intro hy
    have b := Nat.mul_le_mul (show 2001 ≤ y by omega) (show 2001 ≤ y by omega)
    omega

theorem diagonal (n : Nat) :
    (contains none n n ∧ ¬contains (some «rabbi-hanina-b-antigonos») n n) ↔
    1415≤n ∧ n≤2000 := by
  simp [contains]
  by_cases h : n≤1414
  · have b := Nat.mul_le_mul h h
    omega
  · have b := Nat.mul_le_mul (show 1415 ≤ n by omega) (show 1415 ≤ n by omega)
    omega

end Talmud.CircularReach

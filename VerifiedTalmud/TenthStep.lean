import VerifiedTalmud.Catalog

namespace Talmud.TenthStep
open Catalog

/- SOURCE: Jerusalem Talmud Sukkah 5:5:1–3.
MODELING: Treat Jeremiah’s alternatives as opposite one-based numberings on the same finite staircase. The comparison does not identify which convention was used or assert the actual number of steps. -/

def rank (p : Person) (n top bottom : Nat) :=
  p = «rabbi-yirmeyah» ∧ 1 ≤ top ∧ 1 ≤ bottom ∧ top+bottom=n+1

theorem coincidence (n : Nat) :
    rank «rabbi-yirmeyah» n 10 10 ↔ n = 19 := by
  simp [rank]
  <;> omega

theorem otherEnd (n j : Nat) (h : rank «rabbi-yirmeyah» n 10 j) :
    j = n-9 ∧ (j < 10 ↔ n < 19) := by
  unfold rank at h
  omega

theorem gap (n j : Nat) (h : rank «rabbi-yirmeyah» n 10 j) :
    (10-j)+(j-10) = (19-n)+(n-19) := by
  unfold rank at h
  omega

end Talmud.TenthStep

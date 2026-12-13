import VerifiedTalmud.Catalog

namespace Talmud.ThreeOccasions
open Catalog

/- SOURCE: Jerusalem Talmud Bava Kamma 2:6:1.
MODELING: Compare only the thresholds for entering the established classification. Count distinct qualifying days versus qualifying occasions, assuming every represented day contributes at least one occasion. Exclude the different reversion tests. -/

def established (p : Person) (days occasions : Nat) :=
  (p = «rabbi-yehudah-b-ilai» ∧ 3 ≤ days) ∨ (p = «rabbi-meir» ∧ 3 ≤ occasions)

theorem inclusion (d n : Nat) (h : d ≤ n)
    (j : established «rabbi-yehudah-b-ilai» d n) : established «rabbi-meir» d n := by
  have ne : «rabbi-yehudah-b-ilai» ≠ «rabbi-meir» := by decide
  simp [established,ne,Ne.symm ne] at *
  <;> omega

theorem gap (d n : Nat) :
    (established «rabbi-meir» d n ∧ ¬ established «rabbi-yehudah-b-ilai» d n) ↔
    d < 3 ∧ 3 ≤ n := by
  have ne : «rabbi-yehudah-b-ilai» ≠ «rabbi-meir» := by decide
  simp [established,ne,Ne.symm ne]
  <;> omega

theorem repeats (d n extra : Nat) (h : d < 3) :
    (established «rabbi-meir» d (n+extra) ∧ ¬ established «rabbi-yehudah-b-ilai» d (n+extra)) ↔
      3-n ≤ extra := by
  rw [gap]
  omega

end Talmud.ThreeOccasions

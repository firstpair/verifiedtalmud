import VerifiedTalmud.Catalog

namespace Talmud.RepeatedVows
open Catalog

/- SOURCE: Jerusalem Talmud Nazir 1:4:1.
MODELING: Count completed thirty-day cycles under the recurring rule only. A zero does not exclude a different haircut obligation. Plural denotes the explicit formulation about multiple terms. -/

def count (p : Person) (plural : Bool) (days : Nat) :=
  if p = rabi ∧ plural = true then days / 30 else 0

theorem firstDifference (days : Nat) :
    count rabi false days ≠ days / 30 ↔ 30 ≤ days := by
  simp [count] <;> omega

theorem observable (a b : Bool) (n : Nat) :
    count rabi a n = count rabi b n ↔ a = b ∨ n < 30 := by
  cases a <;> cases b <;> simp [count] <;> omega

theorem nextTerm (n : Nat) (a : Bool) :
    count rabi a (n + 30) = count rabi a n + 1 ↔ a = true := by
  cases a <;> simp [count] <;> omega

end Talmud.RepeatedVows

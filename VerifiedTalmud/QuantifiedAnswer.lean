import VerifiedTalmud.Catalog
import VerifiedTalmud.LostCollateral
/-! 43a:8–11,17–19. Combine Rava’s requirement of two measured quantities with the arithmetic of the later Mishnah. Restrict to the numerical test with all other conditions held fixed. -/
namespace Talmud.QuantifiedAnswer
open Catalog

open LostCollateral
def measured (who : Person) (claim answer : Option Nat) :=
  who = «rava» ∧ ∃ c a, claim = some c ∧ answer = some a ∧ 0 < a ∧ a < c

theorem netDebt (l c a : Nat) :
    measured «rava» (some (l-c)) (some (l-a)) ↔ c < a ∧ a < l := by
  simpa [measured,partialDebt] using (opposite_intervals l c a).1

theorem surplus (l c a : Nat) :
    measured «rava» (some (c-l)) (some (a-l)) ↔ l < a ∧ a < c := by
  simpa [measured,partialSurplus] using (opposite_intervals l c a).2

theorem examples (a : Nat) :
    (measured «rava» (some (4-2)) (some (4-a)) ↔ a = 3) ∧
    (measured «rava» (some (8-4)) (some (a-4)) ↔ 5 ≤ a ∧ a ≤ 7) := by
  rw [netDebt,surplus]
  omega

theorem noPrecision (x : Option Nat) :
    ¬ measured «rava» none x ∧ ¬ measured «rava» x none := by
  simp [measured]

end Talmud.QuantifiedAnswer

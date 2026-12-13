import VerifiedTalmud.Catalog

/-!
SOURCE: Niddah 63b:3. Huna bar Hiyya transmits Shmuel's counts. See 63b:8 for the distinction between second and third repetition.
MODEL: Compare counts of like observations, not biological claims or medical advice.
-/
namespace Talmud.CycleThresholds
open Catalog

inductive Pattern where
  | listed | dates | unlisted

def established (report : Person) (k : Pattern) (n : Nat) :=
  report = «rav-huna-b-chiya» ∧
    (match k with | .listed => 1 | .dates => 2 | .unlisted => 3) ≤ n

theorem dateOnly (n : Nat) :
    established «rav-huna-b-chiya» .dates n ∧ ¬ established «rav-huna-b-chiya» .unlisted n ↔
    n = 2 := by
  simp [established]
  omega

theorem allPatterns (n : Nat) :
    (∀ k, established «rav-huna-b-chiya» k n) ↔ 3 ≤ n := by
  constructor
  · exact fun h => (h .unlisted).2
  · intro h k
    cases k <;> simp [established] <;> omega

theorem firstObservation (k : Pattern) :
    established «rav-huna-b-chiya» k 1 ↔ k = .listed := by
  cases k <;> simp [established]

end Talmud.CycleThresholds

import VerifiedTalmud.Catalog
/-! 12a:6–9. Restrict to the two age exceptions. Use discrete ordered ages with later maturity for a turtledove and a past final age for a pigeon. The ruling concerns liability for misuse, not permission to benefit. -/
namespace Talmud.BirdEligibility
open Catalog

inductive Bird where | dove | pigeon deriving DecidableEq
open Bird
def eligible (b : Bird) (bound age : Nat) :=
  match b with
  | dove => bound ≤ age
  | pigeon => age ≤ bound

def future (b : Bird) (bound age : Nat) := ∃ later, age < later ∧ eligible b bound later
def misuse (who : Person) (b : Bird) := who = «shimon-bar-yochai» ∧ b = dove

theorem ageCases (b : Bird) (n a : Nat) (out : ¬ eligible b n a) :
    misuse «shimon-bar-yochai» b ↔ future b n a := by
  cases b
  · exact ⟨fun _ => ⟨n, Nat.lt_of_not_ge out, Nat.le_refl _⟩,fun _ => ⟨rfl,rfl⟩⟩
  · simp [eligible,misuse,future] at *
    omega

theorem notCurrent (n : Nat) (h : n > 0) :
    ∃ a, ¬ eligible dove n a ∧ ¬ eligible pigeon n (n+1) ∧
      misuse «shimon-bar-yochai» dove ∧ ¬ misuse «shimon-bar-yochai» pigeon := by
  exact ⟨0, by simp [eligible,misuse] <;> omega⟩

end Talmud.BirdEligibility

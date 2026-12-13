import VerifiedTalmud.Catalog

namespace Talmud.TimingOfAssessment
open Catalog

/- SOURCE: Makkot 23a:18.
MODELING: Abstract the distinction between an anticipated event during proceedings and one outside them. Use a half-open interval with the end identified with departure. Model only the temporal test. -/

def during (start : Nat) (finish : Nat) (eventTime : Nat) := start≤eventTime ∧ eventTime<finish

def outside (start : Nat) (finish : Nat) (eventTime : Nat) := eventTime<start ∨ finish≤eventTime

theorem partition (start : Nat) (finish : Nat) (eventTime : Nat) : start<finish → ¬during start finish eventTime → outside start finish eventTime ∧ ¬(eventTime<start ∧ finish≤eventTime) := by
  unfold during outside at *
  grind

theorem revisedEnd (start : Nat) (finish : Nat) (eventTime : Nat) : start<finish → ∀ n : Nat, (during start (finish+n) eventTime ∧ ¬during start finish eventTime ↔ finish≤eventTime ∧ eventTime<finish+n) := by
  unfold during at *
  grind

end Talmud.TimingOfAssessment

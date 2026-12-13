import VerifiedTalmud.Catalog

namespace Talmud.FallowAssessment
open Catalog

/- SOURCE: Jerusalem Talmud Yevamot 15:3:5.
MODELING: Meir’s contract for an unworked field. Expected is the appraised amount owed the owner, no assumption about actual harvest. -/

def balance (p : Person) (expected : Nat) (paid : Nat) (due : Nat) := p=«rabbi-meir» ∧ paid≤expected ∧ due+paid=expected

theorem bestAssessment (expected : Nat) (paid : Nat) (due : Nat) : balance «rabbi-meir» expected paid due → (0<due ↔ paid<expected) := by
  unfold balance at *
  grind

theorem reappraisal (expected : Nat) (paid : Nat) (due : Nat) (extra : Nat) : balance «rabbi-meir» expected paid due → (balance «rabbi-meir» (expected+extra) paid (due+extra)) := by
  unfold balance at *
  grind

end Talmud.FallowAssessment

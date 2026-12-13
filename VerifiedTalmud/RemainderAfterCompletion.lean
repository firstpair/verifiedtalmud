import VerifiedTalmud.Catalog

namespace Talmud.RemainderAfterCompletion
open Catalog

/- SOURCE: Jerusalem Talmud Sotah 3:6:4.
MODELING: For the testimony case, compare the unrestricted prohibition with Ila's distinction. Assume completion presupposes taking the handful. -/

def broad (permitted : Prop) := ¬permitted

def ila (p : Person) (completed : Prop) (permitted : Prop) := p=«rabbi-ila-jerusalem» ∧ (permitted ↔ completed)

theorem onlyDisagreement (taken : Prop) (completed : Prop) (permitted : Prop) : ila «rabbi-ila-jerusalem» completed permitted → (completed → taken) → (¬broad permitted ↔ taken ∧ completed) := by
  unfold broad ila at *
  grind

theorem takingDoesNotSettleTheResult (taken : Prop) : taken → ila «rabbi-ila-jerusalem» False False ∧ ila «rabbi-ila-jerusalem» True True ∧ broad False ∧ ¬broad True := by
  unfold broad ila at *
  grind

end Talmud.RemainderAfterCompletion

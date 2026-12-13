import VerifiedTalmud.Catalog

namespace Talmud.ForgottenCourtyard
open Catalog

/- SOURCE: Jerusalem Talmud Eruvin 6:10:1–2.
MODELING: Restrict to one forgotten resident and nonsingleton courts. Inner denotes the residence of that person. -/

def rule (joined : Prop) (inner : Prop) (innerAllowed : Prop) (outerAllowed : Prop) := (innerAllowed ↔ ¬joined ∧ ¬inner) ∧ ¬outerAllowed

theorem diagnosingAPermittedCourt (joined : Prop) (inner : Prop) (innerAllowed : Prop) (outerAllowed : Prop) : rule joined inner innerAllowed outerAllowed → (innerAllowed ∨ outerAllowed ↔ ¬joined ∧ ¬inner) := by
  unfold rule at *
  grind

theorem effectOfJoining (joined : Prop) (inner : Prop) (innerAllowed : Prop) (outerAllowed : Prop) : rule joined inner innerAllowed outerAllowed → ∀ i o : Prop, rule (¬joined) inner i o → (¬(i ↔ innerAllowed) ↔ ¬inner) ∧ (o ↔ outerAllowed) := by
  unfold rule at *
  grind

end Talmud.ForgottenCourtyard

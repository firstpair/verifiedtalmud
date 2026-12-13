import VerifiedTalmud.Catalog

namespace Talmud.ClaimAndEvidence
open Catalog
set_option autoImplicit false

def credible (p : Person) (c e : Prop) := p=«rabban-gamliel» ∧ (c ∨ e) ∨ p=«rabbi-yehoshua-b-hananyah» ∧ e

theorem dispute (c e : Prop) : (credible «rabban-gamliel» c e ∧ ¬ credible «rabbi-yehoshua-b-hananyah» c e) ↔ c ∧ ¬e := by
  have distinct : «rabban-gamliel» ≠ «rabbi-yehoshua-b-hananyah» := by decide
  unfold credible at *
  grind

theorem agreement (c e : Prop) : (credible «rabban-gamliel» c e ↔ credible «rabbi-yehoshua-b-hananyah» c e) ↔ (c → e) := by
  have distinct : «rabban-gamliel» ≠ «rabbi-yehoshua-b-hananyah» := by decide
  unfold credible at *
  grind

end Talmud.ClaimAndEvidence

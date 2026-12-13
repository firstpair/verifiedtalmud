import VerifiedTalmud.Catalog

namespace Talmud.IncidentalCourt
open Catalog
set_option autoImplicit false

def sitting (d o a : Prop) := ((a → d ∨ o) ∧ ¬d)

theorem reconcile (d o a : Prop) (x : sitting d o a) : (a → o) ∧ (¬o → ¬a) := by
  unfold sitting at *
  grind

theorem limits (o a : Prop) : (sitting False o a ↔ (a → o)) ∧ sitting False o False := by
  unfold sitting at *
  grind

end Talmud.IncidentalCourt

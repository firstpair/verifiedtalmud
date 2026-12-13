import VerifiedTalmud.Catalog

namespace Talmud.UnanimityDelay
open Catalog
set_option autoImplicit false

def deliberation (u d c : Prop) := ((u → ¬d) ∧ (c → d))

theorem bar (u d c : Prop) (x : deliberation u d c) : (u → ¬c) ∧ (c → ¬u) := by
  unfold deliberation at *
  grind

theorem converse (d : Prop) : deliberation False d False ∧ (deliberation False d True ↔ d) := by
  unfold deliberation at *
  grind

end Talmud.UnanimityDelay

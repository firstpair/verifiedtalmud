import VerifiedTalmud.Catalog

namespace Talmud.LeavenTiming
open Catalog
set_option autoImplicit false

def release (p : Person) (e b : Prop) := p=«rabbi-shimon-b-lakish» ∧ ((b ↔ ¬e))

theorem distinction (e b : Prop) (h : release «rabbi-shimon-b-lakish» e b) : (¬b ↔ e) ∧ ¬release «rabbi-shimon-b-lakish» (¬e) b := by
  unfold release at *
  grind

theorem counter (b : Prop) (x : release «rabbi-shimon-b-lakish» True b) : ¬b ∧ release «rabbi-shimon-b-lakish» False True := by
  unfold release at *
  grind

end Talmud.LeavenTiming

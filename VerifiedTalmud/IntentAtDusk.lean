import VerifiedTalmud.Catalog

namespace Talmud.IntentAtDusk
open Catalog
set_option autoImplicit false

def alternative (p : Person) (i t : Prop) := p=«rabbi-tarfon» ∧ (i ∨ t)

theorem proof (i t : Prop) : ¬alternative «rabbi-tarfon» i t ↔ ¬i ∧ ¬t := by
  unfold alternative at *
  grind

theorem hall (i t : Prop) (x : alternative «rabbi-tarfon» i t) (k : ¬i) : t ∧ ¬alternative «rabbi-tarfon» i False := by
  unfold alternative at *
  grind

end Talmud.IntentAtDusk

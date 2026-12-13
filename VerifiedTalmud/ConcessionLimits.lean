import VerifiedTalmud.Catalog

namespace Talmud.ConcessionLimits
open Catalog
set_option autoImplicit false

def agrees (p : Person) (c a : Prop) := p=«rabbi-yehoshua-b-hananyah» ∧ (c ∨ a)

theorem individual (c a : Prop) : (agrees «rabbi-yehoshua-b-hananyah» c a ∧ ¬agrees «rabbi-yehoshua-b-hananyah» c False) ↔ a ∧ ¬c := by
  unfold agrees at *
  grind

theorem test (c a : Prop) : ¬ agrees «rabbi-yehoshua-b-hananyah» c a ↔ ¬(c ∨ a) := by
  unfold agrees at *
  grind

end Talmud.ConcessionLimits

import VerifiedTalmud.Catalog

namespace Talmud.MorningPouring
open Catalog
set_option autoImplicit false

def routes (p : Person) (i q : Prop) := p=«rabbi-yehoshua-b-levi» ∧ (i ∨ q)

theorem alternative (i q : Prop) : (routes «rabbi-yehoshua-b-levi» i q ∧ ¬i) ↔ q ∧ ¬i := by
  unfold routes at *
  grind

theorem unneeded (i q : Prop) : ((routes «rabbi-yehoshua-b-levi» i q ↔ routes «rabbi-yehoshua-b-levi» (¬i) q) ↔ q) := by
  unfold routes at *
  grind

end Talmud.MorningPouring

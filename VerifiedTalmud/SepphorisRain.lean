import VerifiedTalmud.Catalog

namespace Talmud.SepphorisRain
open Catalog
set_option autoImplicit false

def fasts (p : Person) (s j : Prop) := p=«rabbi-yehoshua-b-levi» ∧ (s ∧ ¬j)

theorem counter (s j : Prop) (h : fasts «rabbi-yehoshua-b-levi» s j) : ¬(s → j) ∧ ¬(j ↔ s) := by
  unfold fasts at *
  grind

theorem place (s j : Prop) (h : fasts «rabbi-yehoshua-b-levi» s j) (f : Prop → Prop) (x : f True ↔ s) : ¬(f True ↔ j) := by
  unfold fasts at *
  grind

end Talmud.SepphorisRain

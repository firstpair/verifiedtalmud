import VerifiedTalmud.Catalog

namespace Talmud.PeddlerResidence
open Catalog
set_option autoImplicit false

def entry (p : Person) (t s : Prop) := p=«rav-nahman-b-yitzhak» ∧ (t ∨ s)

theorem difference (s : Prop) : (entry «rav-nahman-b-yitzhak» True s ∧ ¬entry «rav-nahman-b-yitzhak» False s) ↔ ¬s := by
  unfold entry at *
  grind

theorem diagnostic (t s : Prop) (h : entry «rav-nahman-b-yitzhak» t s) : (¬t → s) ∧ (¬s → t) ∧ ¬entry «rav-nahman-b-yitzhak» False False := by
  unfold entry at *
  grind

end Talmud.PeddlerResidence

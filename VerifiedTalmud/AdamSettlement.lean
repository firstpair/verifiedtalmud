import VerifiedTalmud.Catalog

namespace Talmud.AdamSettlement
open Catalog
set_option autoImplicit false

def settled (p : Person) (d s : Prop) := p=«rabbi-yose-b-chanina» ∧ ((d → s) ∧ (¬d → ¬s))

theorem retrospect (d s : Prop) (h : settled «rabbi-yose-b-chanina» d s) : (s → d) ∧ (¬s → ¬d) := by
  unfold settled at *
  grind

theorem regions (d s f u : Prop) (h : settled «rabbi-yose-b-chanina» d s) (k : settled «rabbi-yose-b-chanina» f u) : (s ↔ u) ↔ (d ↔ f) := by
  unfold settled at *
  grind

end Talmud.AdamSettlement

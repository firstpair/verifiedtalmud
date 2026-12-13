import VerifiedTalmud.Catalog

namespace Talmud.LiabilityAttribution
open Catalog
set_option autoImplicit false

def reports (p : Person) (h s b : Prop) := p=«rabbi-shimon-b-lakish» ∧ ((h → s) ∧ (¬h → b))

theorem diagnostic (h s b : Prop) (x : reports «rabbi-shimon-b-lakish» h s b) : (s ∨ b) ∧ (¬s → ¬h) ∧ (¬b → h) := by
  unfold reports at *
  grind

theorem coexist (s b : Prop) : (reports «rabbi-shimon-b-lakish» True s b ∧ reports «rabbi-shimon-b-lakish» False s b) ↔ s ∧ b := by
  unfold reports at *
  grind

end Talmud.LiabilityAttribution

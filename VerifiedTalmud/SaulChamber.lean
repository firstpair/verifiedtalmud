import VerifiedTalmud.Catalog

namespace Talmud.SaulChamber
open Catalog
set_option autoImplicit false

def pardon (p : Person) (m v z : Prop) := p=«king-saul» ∧ ((m → z) ∧ (v → z))

theorem paths (m v z : Prop) (h : pardon «king-saul» m v z) : ((m ∨ v) → z) ∧ (¬z → ¬m ∧ ¬v) := by
  unfold pardon at *
  grind

theorem independent : pardon «king-saul» True False True ∧ pardon «king-saul» False True True ∧ ¬pardon «king-saul» True False False := by
  unfold pardon at *
  grind

end Talmud.SaulChamber

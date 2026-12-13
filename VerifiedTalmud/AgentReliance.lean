import VerifiedTalmud.Catalog

namespace Talmud.AgentReliance
open Catalog
set_option autoImplicit false

def compatible (p : Person) (w d : Prop) := p=«rav» ∧ w → d

theorem infer (w d : Prop) (h : compatible «rav» w d) (a : ¬d) : ¬w ∧ ¬compatible «rav» True d := by
  unfold compatible at *
  grind

theorem converse (d : Prop) : compatible «rav» True d ∧ compatible «rav» False d ↔ d := by
  unfold compatible at *
  grind

end Talmud.AgentReliance

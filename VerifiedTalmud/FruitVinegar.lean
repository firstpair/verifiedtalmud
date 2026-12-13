import VerifiedTalmud.Catalog

namespace Talmud.FruitVinegar
open Catalog
set_option autoImplicit false

def contrast (p : Person) (b s d : Prop) := p=«rabbi-elazar-b-yose» ∧ ((s ↔ b) ∧ (d ↔ ¬b))

theorem dilemma (b s d : Prop) (x : contrast «rabbi-elazar-b-yose» b s d) : ¬(s ↔ d) ∧ (d → ¬b) := by
  unfold contrast at *
  grind

theorem state (s d : Prop) : (contrast «rabbi-elazar-b-yose» True s d ∨ contrast «rabbi-elazar-b-yose» False s d) ↔ ¬(s ↔ d) := by
  unfold contrast at *
  grind

end Talmud.FruitVinegar

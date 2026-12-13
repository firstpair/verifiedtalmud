import VerifiedTalmud.Catalog

namespace Talmud.SeparateMourning
open Catalog
set_option autoImplicit false

def rend (p : Person) (s j b : Prop) := p=«king-david» ∧ (s ∨ j ∨ b)

theorem difference (s j b : Prop) : (rend «king-david» s j b ∧ ¬(s ∧ j ∧ b)) ↔ (s ∨ j ∨ b) ∧ (¬s ∨ ¬j ∨ ¬b) := by
  unfold rend at *
  grind

theorem single (j b : Prop) : (rend «king-david» True j b ∧ ¬ rend «king-david» False j b) ↔ ¬j ∧ ¬b := by
  unfold rend at *
  grind

end Talmud.SeparateMourning

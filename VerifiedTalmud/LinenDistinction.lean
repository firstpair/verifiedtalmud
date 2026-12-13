import VerifiedTalmud.Catalog

namespace Talmud.LinenDistinction
open Catalog
set_option autoImplicit false

def linen (p : Person) (g w a : Prop) := p=«rava» ∧ (g ∧ (¬a ∨ w))

theorem split (g w : Prop) : (linen «rava» g w False ∧ ¬linen «rava» g w True) ↔ g ∧ ¬w := by
  unfold linen at *
  grind

theorem common (g w : Prop) : (linen «rava» g w False ∧ linen «rava» g w True) ↔ g ∧ w := by
  unfold linen at *
  grind

end Talmud.LinenDistinction

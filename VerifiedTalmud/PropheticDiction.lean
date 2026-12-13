import VerifiedTalmud.Catalog

namespace Talmud.PropheticDiction
open Catalog
set_option autoImplicit false

def argument (p : Person) (z d : Prop) := p=«rav-zera» ∧ z ∨ p=«rabbi-hizkiyah» ∧ d

theorem survive (z d : Prop) : ((argument «rav-zera» z d ∨ argument «rabbi-hizkiyah» z d) ∧ ¬ argument «rav-zera» z d) ↔ ¬z ∧ d := by
  have distinct : «rav-zera» ≠ «rabbi-hizkiyah» := by decide
  unfold argument at *
  grind

theorem exclusive (z d : Prop) : (¬(argument «rav-zera» z d ↔ argument «rabbi-hizkiyah» z d)) ↔ (z ↔ ¬d) := by
  have distinct : «rav-zera» ≠ «rabbi-hizkiyah» := by decide
  unfold argument at *
  grind

end Talmud.PropheticDiction

import VerifiedTalmud.Catalog

namespace Talmud.GatherableProperty
open Catalog
set_option autoImplicit false

def included (p : Person) (s i w g : Prop) := p=«rav-chisda» ∧ (¬s ∧ (i ∨ w ∧ g))

theorem reach (s i w : Prop) : (included «rav-chisda» s i w True ∧ ¬ included «rav-chisda» s i w False) ↔ ¬s ∧ ¬i ∧ w := by
  unfold included at *
  grind

theorem location (s w g : Prop) : (included «rav-chisda» s True w g ∧ ¬ included «rav-chisda» s False w g) ↔ ¬s ∧ (¬w ∨ ¬g) := by
  unfold included at *
  grind

end Talmud.GatherableProperty

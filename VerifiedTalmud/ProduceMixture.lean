import VerifiedTalmud.Catalog

namespace Talmud.ProduceMixture
open Catalog
set_option autoImplicit false

def transfer (p : Person) (m o : Prop) := p=«rav-zera» ∧ (m ∧ o)

theorem elsewhere (m o : Prop) : (transfer «rav-zera» m o ∧ ¬ transfer «rav-zera» False o) ↔ m ∧ o := by
  unfold transfer at *
  grind

theorem limit (m o : Prop) : (m ∧ ¬ transfer «rav-zera» m o) ↔ m ∧ ¬o := by
  unfold transfer at *
  grind

end Talmud.ProduceMixture

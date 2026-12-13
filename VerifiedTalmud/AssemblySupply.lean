import VerifiedTalmud.Catalog

namespace Talmud.AssemblySupply
open Catalog
set_option autoImplicit false

def compatible (p : Person) (b s w : Prop) := p=«rabbi-yonah» ∧ ((b → ¬w) ∧ s)

theorem counter (w : Prop) : (compatible «rabbi-yonah» True True w ∧ compatible «rabbi-yonah» False True w) ↔ ¬w := by
  unfold compatible at *
  grind

theorem neither (b s w : Prop) (h : compatible «rabbi-yonah» b s w) (k : b) : ¬w ∧ compatible «rabbi-yonah» False s w := by
  unfold compatible at *
  grind

end Talmud.AssemblySupply

import VerifiedTalmud.Catalog

namespace Talmud.SecondKin
open Catalog
set_option autoImplicit false

def paths (p : Person) (d s w : Prop) := p=«rav» ∧ ((d → w) ∧ (s → w))

theorem twoRoutes (d s w : Prop) (x : paths «rav» d s w) : (¬w → ¬d ∧ ¬s) ∧ (d ∨ s → w) := by
  unfold paths at *
  grind

theorem independence (s w : Prop) : (paths «rav» False s w ↔ (s → w)) ∧ (paths «rav» True s w ↔ w) := by
  unfold paths at *
  grind

end Talmud.SecondKin

import VerifiedTalmud.Catalog

namespace Talmud.ThirdHarvestPress
open Catalog
set_option autoImplicit false

def stage (p : Person) (s w g m : Prop) := p=«rabbi-yehudah-b-ilai» ∧ ((¬s ∧ ¬w ∧ ¬g ∧ m) ∨ (s ∧ ¬w ∧ ¬g ∧ ¬m) ∨ (¬s ∧ w ∧ g ∧ ¬m))

theorem eligibility (s w g m : Prop) (h : stage «rabbi-yehudah-b-ilai» s w g m) : (m ↔ ¬s ∧ ¬w) ∧ (g ↔ w) := by
  unfold stage at *
  grind

theorem sort (s w g m : Prop) (h : stage «rabbi-yehudah-b-ilai» s w g m) (k : ¬m) : (s ↔ ¬g) ∧ (g ↔ ¬s) := by
  unfold stage at *
  grind

end Talmud.ThirdHarvestPress

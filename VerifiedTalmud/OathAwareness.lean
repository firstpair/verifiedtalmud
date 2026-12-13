import VerifiedTalmud.Catalog

namespace Talmud.OathAwareness
open Catalog
set_option autoImplicit false

def awareness (p : Person) (e o s : Prop) := p=«rabbi-yochanan-b-napacha» ∧ ((¬e ∧ ¬o → ¬s) ∧ (e ∧ o → ¬s))

theorem mixed (e o s : Prop) (x : awareness «rabbi-yochanan-b-napacha» e o s) (q : s) : (e ↔ ¬o) ∧ (o ↔ ¬e) := by
  unfold awareness at *
  grind

theorem undecided (e o : Prop) : (awareness «rabbi-yochanan-b-napacha» e o True ∧ awareness «rabbi-yochanan-b-napacha» e o False) ↔ ¬(e ↔ o) := by
  unfold awareness at *
  grind

end Talmud.OathAwareness

import VerifiedTalmud.Catalog

namespace Talmud.DrainReach
open Catalog
set_option autoImplicit false

def site (p : Person) (l s r : Prop) := p=«rabbi-yochanan-b-napacha» ∧ ((l → r) ∧ (s → ¬r))

theorem separation (l s r : Prop) (x : site «rabbi-yochanan-b-napacha» l s r) : ¬(l ∧ s) ∧ (l ∨ s → (r ↔ l)) := by
  unfold site at *
  grind

theorem other (l s : Prop) : (site «rabbi-yochanan-b-napacha» l s True ∧ site «rabbi-yochanan-b-napacha» l s False) ↔ ¬l ∧ ¬s := by
  unfold site at *
  grind

end Talmud.DrainReach

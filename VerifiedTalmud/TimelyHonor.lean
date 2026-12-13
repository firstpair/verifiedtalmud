import VerifiedTalmud.Catalog

namespace Talmud.TimelyHonor
open Catalog
set_option autoImplicit false

def explanation (p : Person) (h f t r : Prop) := p=«rabbi-yochanan-b-napacha» ∧ (h ∧ ¬f ∧ (h ↔ t ∨ r))

theorem residual (h f t r : Prop) (x : explanation «rabbi-yochanan-b-napacha» h f t r) (n : ¬t) : r ∧ ¬f := by
  unfold explanation at *
  grind

theorem underdetermined : explanation «rabbi-yochanan-b-napacha» True False False True ∧ explanation «rabbi-yochanan-b-napacha» True False True False := by
  unfold explanation at *
  grind

end Talmud.TimelyHonor

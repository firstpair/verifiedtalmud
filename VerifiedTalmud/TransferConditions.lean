import VerifiedTalmud.Catalog

namespace Talmud.TransferConditions
open Catalog
set_option autoImplicit false

def hand (speaker : Person) (p j d : Prop) := speaker=«rabbi-yochanan-b-napacha» ∧ (p ∧ (¬j ∨ d))

theorem ownership (j d : Prop) : (hand «rabbi-yochanan-b-napacha» True j d ∧ ¬ hand «rabbi-yochanan-b-napacha» False j d) ↔ ¬j ∨ d := by
  unfold hand at *
  grind

theorem certainty (p j : Prop) : (hand «rabbi-yochanan-b-napacha» p j True ∧ ¬ hand «rabbi-yochanan-b-napacha» p j False) ↔ p ∧ j := by
  unfold hand at *
  grind

end Talmud.TransferConditions

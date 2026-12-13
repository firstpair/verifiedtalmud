import VerifiedTalmud.Catalog

namespace Talmud.MissingQuantity
open Catalog
set_option autoImplicit false

def criterion (p : Person) (m l : Prop) := p=«rabbi-yochanan-b-napacha» ∧ (l → m)

theorem counter (m l : Prop) : ¬ criterion «rabbi-yochanan-b-napacha» m l ↔ ¬m ∧ l := by
  unfold criterion at *
  grind

theorem converse (m : Prop) : (criterion «rabbi-yochanan-b-napacha» m False ∧ ¬ criterion «rabbi-yochanan-b-napacha» m True) ↔ ¬m := by
  unfold criterion at *
  grind

end Talmud.MissingQuantity

import VerifiedTalmud.Catalog

namespace Talmud.WickReasons
open Catalog
set_option autoImplicit false

def reasons (p : Person) (r m a : Prop) := p=«rabbi-yochanan-b-napacha» ∧ ((r ∨ ¬m) ↔ a)

theorem holiday (m a : Prop) (x : reasons «rabbi-yochanan-b-napacha» False m a) (h : a) : ¬m ∧ ¬reasons «rabbi-yochanan-b-napacha» False True a := by
  unfold reasons at *
  grind

theorem hidden (r a : Prop) : (reasons «rabbi-yochanan-b-napacha» r True a ∧ reasons «rabbi-yochanan-b-napacha» r False a) ↔ r ∧ a := by
  unfold reasons at *
  grind

end Talmud.WickReasons

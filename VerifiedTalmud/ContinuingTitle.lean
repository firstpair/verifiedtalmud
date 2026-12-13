import VerifiedTalmud.Catalog

namespace Talmud.ContinuingTitle
open Catalog
set_option autoImplicit false

def continues (p : Person) (a k : Prop) := p=«rabbi-yochanan-b-napacha» ∧ (a ∧ k)

theorem widow (a : Prop) : (continues «rabbi-yochanan-b-napacha» a True ∧ ¬continues «rabbi-yochanan-b-napacha» a False) ↔ a := by
  unfold continues at *
  grind

theorem restoration (k : Prop) : ¬continues «rabbi-yochanan-b-napacha» False k ∧ (continues «rabbi-yochanan-b-napacha» True k ↔ k) := by
  unfold continues at *
  grind

end Talmud.ContinuingTitle

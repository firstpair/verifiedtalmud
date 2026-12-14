import VerifiedTalmud.Catalog

namespace Talmud.PostureException
open Catalog
set_option autoImplicit false

def allowed (p : Person) (r d : Prop) := p=«rabbi-yochanan-b-napacha» ∧ (¬r ∨ d)

theorem split (d : Prop) : (allowed «rabbi-yochanan-b-napacha» False d ∧ ¬allowed «rabbi-yochanan-b-napacha» True d) ↔ ¬d := by
  unfold allowed at *
  grind

theorem scope (r : Prop) : (allowed «rabbi-yochanan-b-napacha» r True ∧ ¬allowed «rabbi-yochanan-b-napacha» r False) ↔ r := by
  unfold allowed at *
  grind

end Talmud.PostureException

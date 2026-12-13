import VerifiedTalmud.Catalog

namespace Talmud.TextileSeparation
open Catalog
set_option autoImplicit false

def contact (p : Person) (m l : Prop) := p=«ulla» ∧ (m ∨ l)

theorem dispute (l : Prop) : (contact «ulla» True l ∧ ¬contact «ulla» False l) ↔ ¬l := by
  unfold contact at *
  grind

theorem parent (m : Prop) : (contact «ulla» m True ∧ ¬contact «ulla» m False) ↔ ¬m := by
  unfold contact at *
  grind

end Talmud.TextileSeparation

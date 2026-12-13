import VerifiedTalmud.Catalog

namespace Talmud.ShortSale
open Catalog
set_option autoImplicit false

def fits (p : Person) (s t : Prop) := p=«rabbi-yirmeyah» ∧ s → t

theorem independent (t : Prop) : fits «rabbi-yirmeyah» False t ∧ (fits «rabbi-yirmeyah» True t ↔ t) := by
  unfold fits at *
  grind

theorem range (s : Prop) : fits «rabbi-yirmeyah» s True ∧ fits «rabbi-yirmeyah» s False ↔ ¬s := by
  unfold fits at *
  grind

end Talmud.ShortSale

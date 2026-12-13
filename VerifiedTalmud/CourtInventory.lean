import VerifiedTalmud.Catalog

namespace Talmud.CourtInventory
open Catalog
set_option autoImplicit false

def gain (p : Person) (d c : Prop) := p=«rabbi-ila-jerusalem» ∧ (d ∧ c)

theorem distinction (d c : Prop) : (d ∧ ¬gain «rabbi-ila-jerusalem» d c) ↔ d ∧ ¬c := by
  unfold gain at *
  grind

theorem joint (d c : Prop) (x : ¬gain «rabbi-ila-jerusalem» d c) : (gain «rabbi-ila-jerusalem» True c ↔ ¬d ∧ c) ∧ (gain «rabbi-ila-jerusalem» d True ↔ d ∧ ¬c) := by
  unfold gain at *
  grind

end Talmud.CourtInventory

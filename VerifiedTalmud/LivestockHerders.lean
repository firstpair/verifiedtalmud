import VerifiedTalmud.Catalog

namespace Talmud.LivestockHerders
open Catalog
set_option autoImplicit false

def excluded (p : Person) (h s l : Prop) := p=«rava» ∧ (h ∨ s ∧ l)

theorem location (h s : Prop) : excluded «rava» h s True ∧ ¬excluded «rava» h s False ↔ ¬h ∧ s := by
  unfold excluded at *
  grind

theorem activity (s l : Prop) : excluded «rava» True s l ∧ ¬excluded «rava» False s l ↔ ¬s ∨ ¬l := by
  unfold excluded at *
  grind

end Talmud.LivestockHerders

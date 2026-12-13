import VerifiedTalmud.Catalog

namespace Talmud.SubstituteKeeper
open Catalog
set_option autoImplicit false

def objection (p : Person) (d t : Prop) := p=«rava» ∧ (d ∨ ¬t)

theorem upgrade (d t : Prop) : objection «rava» d t ∧ ¬d ↔ ¬d ∧ ¬t := by
  unfold objection at *
  grind

theorem remove (d t : Prop) : ¬objection «rava» d t ↔ ¬d ∧ t := by
  unfold objection at *
  grind

end Talmud.SubstituteKeeper

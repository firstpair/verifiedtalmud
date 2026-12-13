import VerifiedTalmud.Catalog

namespace Talmud.SprinklingAccount
open Catalog
set_option autoImplicit false

def objection (p : Person) (s v f : Prop) := p=«rebbi-aha-b-isaac» ∧ (s ∧ v ∧ f)

theorem scope (s v f : Prop) (x : objection «rebbi-aha-b-isaac» s v f) : ¬(v ↔ ¬f) ∧ ¬(s → ¬v) := by
  unfold objection at *
  grind

theorem agency (v f : Prop) : (objection «rebbi-aha-b-isaac» True v f ∧ ¬objection «rebbi-aha-b-isaac» False v f) ↔ v ∧ f := by
  unfold objection at *
  grind

end Talmud.SprinklingAccount

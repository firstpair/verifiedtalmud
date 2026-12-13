import VerifiedTalmud.Catalog

namespace Talmud.CoWifeLink
open Catalog
set_option autoImplicit false

def coWife (p : Person) (a b : Prop) := p=«rabbi-meir» ∧ (¬a → ¬b)

theorem objection (a b : Prop) : (¬a ∧ b) ↔ ¬coWife «rabbi-meir» a b := by
  unfold coWife at *
  grind

theorem symmetry (a b : Prop) : (coWife «rabbi-meir» a b ∧ coWife «rabbi-meir» b a) ↔ (a ↔ b) := by
  unfold coWife at *
  grind

end Talmud.CoWifeLink

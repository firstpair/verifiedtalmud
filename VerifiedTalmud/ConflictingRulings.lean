import VerifiedTalmud.Catalog

namespace Talmud.ConflictingRulings
open Catalog
set_option autoImplicit false

def tension (p : Person) (a u : Prop) := p=«rabbi-yochanan-b-napacha» ∧ a ∧ u

theorem reconcile (a u : Prop) : ¬tension «rabbi-yochanan-b-napacha» a u ↔ ¬a ∨ ¬u := by
  unfold tension at *
  grind

theorem channel (a u : Prop) (a1 : u) : ¬tension «rabbi-yochanan-b-napacha» a u ↔ ¬a := by
  unfold tension at *
  grind

end Talmud.ConflictingRulings

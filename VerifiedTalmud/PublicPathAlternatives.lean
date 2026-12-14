import VerifiedTalmud.Catalog

namespace Talmud.PublicPathAlternatives
open Catalog
set_option autoImplicit false

def objection (p : Person) (r : Prop) (_alternate : Prop) := p=«rabbi-yochanan-b-napacha» ∧ (r)

theorem challenge (r a : Prop) (x : objection «rabbi-yochanan-b-napacha» r a) (k : a) : ¬(r → ¬a) ∧ objection «rabbi-yochanan-b-napacha» r False := by
  unfold objection at *
  grind

theorem conflict (r a : Prop) (x : objection «rabbi-yochanan-b-napacha» r a) : ((r ↔ ¬a) ↔ ¬a) := by
  unfold objection at *
  grind

end Talmud.PublicPathAlternatives

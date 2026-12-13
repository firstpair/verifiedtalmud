import VerifiedTalmud.Catalog

namespace Talmud.QualifiedAgent
open Catalog
set_option autoImplicit false

def necessary (p : Person) (q a : Prop) := p=«rabbi-yochanan-b-napacha» ∧ (a → q)

theorem converse (q a : Prop) : necessary «rabbi-yochanan-b-napacha» q a ∧ ¬(q → a) ↔ q ∧ ¬a := by
  unfold necessary at *
  grind

theorem limit (q : Prop) : necessary «rabbi-yochanan-b-napacha» q True ∧ necessary «rabbi-yochanan-b-napacha» q False ↔ q := by
  unfold necessary at *
  grind

end Talmud.QualifiedAgent

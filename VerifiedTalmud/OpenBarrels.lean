import VerifiedTalmud.Catalog

namespace Talmud.OpenBarrels
open Catalog
set_option autoImplicit false

def permitted (p : Person) (o f : Prop) := p=«rabbi-yochanan-b-napacha» ∧ (o ∨ f)

theorem openOnly (f : Prop) : (permitted «rabbi-yochanan-b-napacha» True f ∧ ¬permitted «rabbi-yochanan-b-napacha» False f) ↔ ¬f := by
  unfold permitted at *
  grind

theorem recover (o f g : Prop) (h : permitted «rabbi-yochanan-b-napacha» o f) (k : permitted «rabbi-yochanan-b-napacha» o g) (a : ¬(f ∧ g)) : o ∧ permitted «rabbi-yochanan-b-napacha» o False := by
  unfold permitted at *
  grind

end Talmud.OpenBarrels

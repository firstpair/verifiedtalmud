import VerifiedTalmud.Catalog

namespace Talmud.FieldDischarge
open Catalog
set_option autoImplicit false

def additions (p : Person) (i f a : Prop) := p=«rabbi-yochanan-b-napacha» ∧ ((i → f) ∧ (f → ¬a))

theorem intent (i f a : Prop) (x : additions «rabbi-yochanan-b-napacha» i f a) (y : a) : ¬i ∧ ¬f := by
  unfold additions at *
  grind

theorem missing (i : Prop) : (additions «rabbi-yochanan-b-napacha» i False False ∧ additions «rabbi-yochanan-b-napacha» i False True) ↔ ¬i := by
  unfold additions at *
  grind

end Talmud.FieldDischarge

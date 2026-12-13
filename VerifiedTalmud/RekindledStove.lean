import VerifiedTalmud.Catalog

namespace Talmud.RekindledStove
open Catalog
set_option autoImplicit false

def precedent (p : Person) (a c f : Prop) := p=«rabbi-yochanan-b-napacha» ∧ (a ∧ c → f)

theorem condition (a c f : Prop) (x : precedent «rabbi-yochanan-b-napacha» a c f) (e : c) (k : ¬f) : ¬a := by
  unfold precedent at *
  grind

theorem limit : precedent «rabbi-yochanan-b-napacha» False True False ∧ precedent «rabbi-yochanan-b-napacha» False True True := by
  unfold precedent at *
  grind

end Talmud.RekindledStove

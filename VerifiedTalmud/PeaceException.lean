import VerifiedTalmud.Catalog

namespace Talmud.PeaceException
open Catalog
set_option autoImplicit false

def reading (p : Person) (c f : Prop) := p=«rabbi-chiyya» ∧ c ∧ ¬f

theorem limit (c f : Prop) (x : reading «rabbi-chiyya» c f) : ¬(c → f) ∧ ¬(¬f → ¬c) := by
  unfold reading at *
  grind

theorem uniform (c f : Prop) (x : reading «rabbi-chiyya» c f) : ¬∃ r : Prop, (r ↔ c) ∧ (r ↔ f) := by
  unfold reading at *
  grind

end Talmud.PeaceException

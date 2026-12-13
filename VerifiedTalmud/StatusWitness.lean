import VerifiedTalmud.Catalog

namespace Talmud.StatusWitness
open Catalog
set_option autoImplicit false

def eligible (p : Person) (w r : Prop) := p=«rav-nachman-b-yaakov» ∧ ¬(w ∧ r)

theorem exception (w : Prop) : eligible «rav-nachman-b-yaakov» w False ∧ ¬eligible «rav-nachman-b-yaakov» w True ↔ w := by
  unfold eligible at *
  grind

theorem general (w r : Prop) (x : ¬eligible «rav-nachman-b-yaakov» w r) : eligible «rav-nachman-b-yaakov» False r ∧ eligible «rav-nachman-b-yaakov» w False ∧ w := by
  unfold eligible at *
  grind

end Talmud.StatusWitness

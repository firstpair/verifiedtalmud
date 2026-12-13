import VerifiedTalmud.Catalog

namespace Talmud.LaterOwnerless
open Catalog
set_option autoImplicit false

def exempt (p : Person) (a t : Prop) := p=«rav-huna» ∧ (¬a ∨ ¬t)

theorem late (a t : Prop) : exempt «rav-huna» a t ∧ a ↔ a ∧ ¬t := by
  unfold exempt at *
  grind

theorem witness (a t : Prop) (h : exempt «rav-huna» a t) (e : a ∨ t) : (a ↔ ¬t) ∧ (t ↔ ¬a) := by
  unfold exempt at *
  grind

end Talmud.LaterOwnerless

import VerifiedTalmud.Catalog

namespace Talmud.OrphansAdmissionRoute
open Catalog
set_option autoImplicit false

def answer (p : Person) (a c j : Prop) := p=«rabbi-yochanan-b-napacha» ∧ ((j ↔ c ∨ a))

theorem exception (a c j : Prop) (x : answer «rabbi-yochanan-b-napacha» a c j) (k : j ∧ ¬c) : a ∧ ¬(answer «rabbi-yochanan-b-napacha» False c j) := by
  unfold answer at *
  grind

theorem indistinguishable (a : Prop) : (answer «rabbi-yochanan-b-napacha» a True True ∧ answer «rabbi-yochanan-b-napacha» a False True) ↔ a := by
  unfold answer at *
  grind

end Talmud.OrphansAdmissionRoute

import VerifiedTalmud.Catalog

namespace Talmud.ShepherdAssessment
open Catalog
set_option autoImplicit false

def objection (p : Person) (c l a : Prop) := p=«rav-sheshet» ∧ ((l ↔ c) ∧ (a → l))

theorem test (c l a : Prop) (h : objection «rav-sheshet» c l a) (x : ¬c) : ¬l ∧ ¬a := by
  unfold objection at *
  grind

theorem scope : objection «rav-sheshet» True True True ∧ ¬objection «rav-sheshet» False True True := by
  unfold objection at *
  grind

end Talmud.ShepherdAssessment

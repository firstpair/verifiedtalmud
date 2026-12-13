import VerifiedTalmud.Catalog

namespace Talmud.SeparateBlessings
open Catalog
set_option autoImplicit false

def complete (p : Person) (x z : Prop) := p=«rabbi-yishmael-b-elisha» ∧ x ∨ p=«rabbi-akiva» ∧ x ∧ z

theorem gap (x z : Prop) : complete «rabbi-yishmael-b-elisha» x z ∧ ¬complete «rabbi-akiva» x z ↔ x ∧ ¬z := by
  have distinct : «rabbi-yishmael-b-elisha» ≠ «rabbi-akiva» := by decide
  unfold complete at *
  grind

theorem common (x z : Prop) : complete «rabbi-akiva» x z ∧ complete «rabbi-yishmael-b-elisha» x z ↔ x ∧ z := by
  have distinct : «rabbi-yishmael-b-elisha» ≠ «rabbi-akiva» := by decide
  unfold complete at *
  grind

end Talmud.SeparateBlessings

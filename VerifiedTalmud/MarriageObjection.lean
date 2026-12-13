import VerifiedTalmud.Catalog

namespace Talmud.MarriageObjection
open Catalog
set_option autoImplicit false

def question (p : Person) (c g : Prop) := p=«rava» ∧ (c ∨ g)

theorem possibility (c g : Prop) : (question «rava» c g ∧ ¬c) ↔ g ∧ ¬c := by
  unfold question at *
  grind

theorem objection (c g : Prop) (h : question «rava» c g) (k : ¬g) : c ∧ ¬ question «rava» False g := by
  unfold question at *
  grind

end Talmud.MarriageObjection

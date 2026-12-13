import VerifiedTalmud.Catalog

namespace Talmud.CanopyObjections
open Catalog
set_option autoImplicit false

def objection (p : Person) (e c : Prop) := p=«rava» ∧ e ∨ c

theorem answer (e c : Prop) : ¬objection «rava» e c ↔ ¬e ∧ ¬c := by
  unfold objection at *
  grind

theorem single (e c : Prop) (h : objection «rava» e c) : (objection «rava» e False ↔ ¬objection «rava» False c) ↔ ¬(e ∧ c) := by
  unfold objection at *
  grind

end Talmud.CanopyObjections

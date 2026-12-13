import VerifiedTalmud.Catalog

namespace Talmud.OathObjection
open Catalog
set_option autoImplicit false

def repeatable (p : Person) (v c f : Prop) := p=«shimon-bar-yochai» ∧ (v ∨ ¬c ∨ f)

theorem objection (v c f : Prop) (h : repeatable «shimon-bar-yochai» v c f) (a : ¬v) (b : c) : f ∧ ¬ repeatable «shimon-bar-yochai» v c (¬f) := by
  unfold repeatable at *
  grind

theorem location (v f : Prop) : (repeatable «shimon-bar-yochai» v False f ∧ ¬ repeatable «shimon-bar-yochai» v True f) ↔ ¬v ∧ ¬f := by
  unfold repeatable at *
  grind

end Talmud.OathObjection

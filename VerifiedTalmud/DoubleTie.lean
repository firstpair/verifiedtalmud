import VerifiedTalmud.Catalog

namespace Talmud.DoubleTie
open Catalog
set_option autoImplicit false

def allocation (p : Person) (a b : Prop) := p=«shimon-bar-yochai» ∧ (a ∧ ¬b ∨ b ∧ ¬a)

theorem complement (a b : Prop) (x : allocation «shimon-bar-yochai» a b) : (a ↔ ¬b) ∧ allocation «shimon-bar-yochai» b a := by
  unfold allocation at *
  grind

theorem contrast (a b : Prop) (x : allocation «shimon-bar-yochai» a b) : ¬(¬a ∧ ¬b) ∧ ¬(a ∧ b) := by
  unfold allocation at *
  grind

end Talmud.DoubleTie

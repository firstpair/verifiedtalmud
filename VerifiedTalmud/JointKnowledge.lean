import VerifiedTalmud.Catalog

namespace Talmud.JointKnowledge
open Catalog
set_option autoImplicit false

def knowledge (p : Person) (k c l : Prop) := p=«shimon-bar-yochai» ∧ ((l → k) ∧ (k → c))

theorem diagnosis (k c l : Prop) (x : knowledge «shimon-bar-yochai» k c l) (h : ¬c) : ¬l ∧ ¬k := by
  unfold knowledge at *
  grind

theorem objection (c : Prop) : (knowledge «shimon-bar-yochai» False c False ∧ knowledge «shimon-bar-yochai» True c True) ↔ c := by
  unfold knowledge at *
  grind

end Talmud.JointKnowledge

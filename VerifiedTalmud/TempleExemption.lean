import VerifiedTalmud.Catalog

namespace Talmud.TempleExemption
open Catalog
set_option autoImplicit false

def role (p : Person) (c h t l : Prop) := p=«shimon-bar-yochai» ∧ (¬(c ∧ h) ∧ (l ↔ ¬c ∧ ¬(h ∧ t)))

theorem diagnose (c h t l : Prop) (x : role «shimon-bar-yochai» c h t l) (q : ¬l) (r : ¬c) : h ∧ t := by
  unfold role at *
  grind

theorem contrast (c h : Prop) : (role «shimon-bar-yochai» c h False True ∧ role «shimon-bar-yochai» c h True False) ↔ ¬c ∧ h := by
  unfold role at *
  grind

end Talmud.TempleExemption

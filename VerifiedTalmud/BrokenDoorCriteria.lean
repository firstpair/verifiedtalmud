import VerifiedTalmud.Catalog

namespace Talmud.BrokenDoorCriteria
open Catalog
set_option autoImplicit false

def exemption (p : Person) (c l s x : Prop) := p=«rava» ∧ (x ↔ (s ∧ ¬c) ∨ (¬s ∧ ¬l))

theorem agreement (c l x : Prop) : (exemption «rava» c l True x ∧ exemption «rava» c l False x) ↔ ((c ↔ l) ∧ (x ↔ ¬c)) := by
  unfold exemption at *
  grind

theorem infer (c l s x : Prop) (h : exemption «rava» c l s x) (k : c ∧ ¬l) : (x ↔ ¬s) ∧ ¬(exemption «rava» c l (¬s) x) := by
  unfold exemption at *
  grind

end Talmud.BrokenDoorCriteria

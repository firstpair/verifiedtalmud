import VerifiedTalmud.Catalog

namespace Talmud.CouncilAssessment
open Catalog
set_option autoImplicit false

def charge (p : Person) (t e a : Nat) (x : Prop) := p=«rabbi-ammi» ∧ ((x ∧ a=e ∧ t=0) ∨ (¬x ∧ t=e ∧ a=0))

theorem allocation (t e a : Nat) (x : Prop) (h : charge «rabbi-ammi» t e a x) : t+a=e ∧ (t=0 ∨ a=0) := by
  unfold charge at *
  grind

theorem recover (t e a : Nat) (x y : Prop) (h : charge «rabbi-ammi» t e a x) (k : charge «rabbi-ammi» t e a y) (u : 0<e) : (x ↔ y) ∧ (x ↔ t<a) := by
  unfold charge at *
  grind

end Talmud.CouncilAssessment

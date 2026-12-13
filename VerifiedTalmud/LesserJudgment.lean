import VerifiedTalmud.Catalog

namespace Talmud.LesserJudgment
open Catalog
set_option autoImplicit false

def lesser (p : Person) (a b z : Nat) := p=«shimon-bar-yochai» ∧ (a<b ∧ z=a)

theorem opposite (a b z : Nat) (x : lesser «shimon-bar-yochai» a b z) : ¬lesser «shimon-bar-yochai» b a z ∧ z<b := by
  unfold lesser at *
  grind

theorem stability (a b z d : Nat) (x : lesser «shimon-bar-yochai» a b z) : lesser «shimon-bar-yochai» (a+d) b (z+d) ↔ d<b-a := by
  unfold lesser at *
  grind

end Talmud.LesserJudgment

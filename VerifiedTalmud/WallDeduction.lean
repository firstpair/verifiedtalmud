import VerifiedTalmud.Catalog

namespace Talmud.WallDeduction
open Catalog
set_option autoImplicit false

def meets (p : Person) (f t : Nat) := p=«shimon-bar-yochai» ∧ 3≤f ∧ 4≤f+t

theorem extra (f t : Nat) (x : 2≤f) (y : 3≤f+t) : ¬meets «shimon-bar-yochai» f t ↔ f=2 ∨ f+t=3 := by
  unfold meets at *
  grind

theorem upgrade (f t : Nat) (x : 0<t) : (¬meets «shimon-bar-yochai» f t ∧ meets «shimon-bar-yochai» (f+1) (t-1)) ↔ f=2 ∧ 2≤t := by
  unfold meets at *
  grind

end Talmud.WallDeduction

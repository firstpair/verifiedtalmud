import VerifiedTalmud.Catalog

namespace Talmud.FourthSideMinimum
open Catalog
set_option autoImplicit false

def walls (p : Person) (f t : Nat) := p=«shimon-bar-yochai» ∧ (3≤f ∧ 4≤f+t)

theorem boundary (f t : Nat) : (walls «shimon-bar-yochai» f t ↔ 4≤f ∨ f=3 ∧ 0<t) := by
  unfold walls at *
  grind

theorem difference (f t : Nat) (h : 2≤f ∧ 3≤f+t) : (¬walls «shimon-bar-yochai» f t ↔ f=2 ∨ f+t=3) := by
  unfold walls at *
  grind

end Talmud.FourthSideMinimum

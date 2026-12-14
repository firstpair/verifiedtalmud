import VerifiedTalmud.Catalog

namespace Talmud.AramaicRescueTest
open Catalog
set_option autoImplicit false

def rescue (p : Person) (r b s : Prop) := p=«shimon-bar-yochai» ∧ ((r ∧ b → s))

theorem counterexample (r b s : Prop) (x : rescue «shimon-bar-yochai» r b s) (a : r ∧ b) (i : Prop) (h : ¬i) : s ∧ ¬(s → i) := by
  unfold rescue at *
  grind

theorem limits (r b : Prop) : (rescue «shimon-bar-yochai» r b True ∧ rescue «shimon-bar-yochai» r b False) ↔ ¬r ∨ ¬b := by
  unfold rescue at *
  grind

end Talmud.AramaicRescueTest

import VerifiedTalmud.Catalog

namespace Talmud.VineyardGaps
open Catalog
set_option autoImplicit false

def dense (p : Person) (d : Nat) (v : Prop) := p=«shimon-bar-yochai» ∧ ((d<4 → ¬v))

theorem thin (d : Nat) (x : dense «shimon-bar-yochai» d True) : 4≤d ∧ 4≤2*d := by
  unfold dense at *
  grind

theorem alternate (d : Nat) : (¬dense «shimon-bar-yochai» d True ∧ dense «shimon-bar-yochai» (2*d) True) ↔ d=2 ∨ d=3 := by
  unfold dense at *
  grind

end Talmud.VineyardGaps

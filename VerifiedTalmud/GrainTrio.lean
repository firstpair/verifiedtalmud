import VerifiedTalmud.Catalog

namespace Talmud.GrainTrio
open Catalog
set_option autoImplicit false

def mix (p : Person) (w b s : Nat) :=
  p = «rabbi-yehudah-b-ilai» ∧ ((2 ≤ w ∧ 1 ≤ b) ∨ (1 ≤ w ∧ 2 ≤ b) ∨ (1 ≤ w ∧ 1 ≤ b ∧ 1 ≤ s))

theorem reduce (w b s : Nat) : mix «rabbi-yehudah-b-ilai» w b s ↔ 0 < w ∧ 0 < b ∧ 3 ≤ w+b+s := by
  unfold mix at *
  grind

theorem last (w b s : Nat) :
    (¬mix «rabbi-yehudah-b-ilai» w b s ∧ mix «rabbi-yehudah-b-ilai» w b (s+1)) ↔ w=1 ∧ b=1 ∧ s=0 := by
  unfold mix at *
  grind

end Talmud.GrainTrio

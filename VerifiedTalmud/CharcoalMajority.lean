import VerifiedTalmud.Catalog

namespace Talmud.CharcoalMajority
open Catalog
set_option autoImplicit false

def sufficient (p : Person) (coal : Prop) (lit total : Nat) :=
  2*lit > total ∨ (p = «rabbi-yehudah-b-ilai» ∧ coal ∧ 0 < lit)

theorem margin (l n : Nat) (c : Prop) :
    sufficient «rabbi-yehudah-b-ilai» c l n ∧ 2*l ≤ n ↔ c ∧ 0 < l ∧ 2*l ≤ n := by
  unfold sufficient at *
  grind

theorem failure (l n : Nat) (c : Prop) :
    (sufficient «rabbi-yehudah-b-ilai» c l n ∧ ¬sufficient «rabbi-yehudah-b-ilai» c l (n+1)) ↔
    ¬c ∧ 2*l = n+1 := by
  unfold sufficient at *
  grind

end Talmud.CharcoalMajority

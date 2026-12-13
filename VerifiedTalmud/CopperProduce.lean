import VerifiedTalmud.Catalog

namespace Talmud.CopperProduce
open Catalog
set_option autoImplicit false

def redeem (p : Person) (c r j : Prop) := p=«rabbi-meir» ∧ ((c → r) ∧ (j → ¬r))

theorem difference (c r j : Prop) (x : redeem «rabbi-meir» c r j) (q : c) : r ∧ ¬j := by
  unfold redeem at *
  grind

theorem separation (c j : Prop) : (redeem «rabbi-meir» c True j ∨ redeem «rabbi-meir» c False j) ↔ ¬(c ∧ j) := by
  unfold redeem at *
  grind

end Talmud.CopperProduce

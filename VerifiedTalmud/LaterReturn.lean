import VerifiedTalmud.Catalog

namespace Talmud.LaterReturn
open Catalog
set_option autoImplicit false

def separate (p : Person) (t w : Nat) (b : Prop) := p=«rabbi-meir» ∧ (b ∨ t<w)

theorem gap (t w : Nat) : separate «rabbi-meir» t w True ∧ ¬separate «rabbi-meir» t w False ↔ w≤t := by
  unfold separate at *
  grind

theorem shift (t w k : Nat) (h : separate «rabbi-meir» t w False) : ¬separate «rabbi-meir» (t+k) w False ↔ w-t≤k := by
  unfold separate at *
  grind

end Talmud.LaterReturn

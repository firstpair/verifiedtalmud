import VerifiedTalmud.Catalog

namespace Talmud.StudentDecision
open Catalog
set_option autoImplicit false

def fault (p : Person) (n : Nat) (e d : Prop) := p=«rav» ∧ ¬((40≤n ∨ e) ↔ d)

theorem early (n : Nat) (e d : Prop) (x : n<40) : fault «rav» n e d ↔ ¬(e ↔ d) := by
  unfold fault at *
  grind

theorem crossing (n k : Nat) (e d : Prop) (x : n<40) : ¬(fault «rav» n e d ↔ fault «rav» (n+k) e d) ↔ ¬e ∧ 40-n≤k := by
  unfold fault at *
  grind

end Talmud.StudentDecision

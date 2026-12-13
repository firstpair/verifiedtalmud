import VerifiedTalmud.Catalog

namespace Talmud.MinorityGround
open Catalog
set_option autoImplicit false

def concern (p : Person) (a b : Nat) := p=«rabbi-meir» ∧ (0<a ∧ a<b)

theorem rise (a b k : Nat) (x : concern «rabbi-meir» a b) : concern «rabbi-meir» a (b+k) ∧ 2*a<a+b+k := by
  unfold concern at *
  grind

theorem shift (a b k : Nat) (x : concern «rabbi-meir» a b) : concern «rabbi-meir» (a+k) b ↔ k<b-a := by
  unfold concern at *
  grind

end Talmud.MinorityGround

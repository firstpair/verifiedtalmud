import VerifiedTalmud.Catalog

namespace Talmud.InjuryExcessTest
open Catalog
set_option autoImplicit false

def net (p : Person) (a b d : Nat) := p=«rabbi-akiva» ∧ (d=a-b)

theorem threshold (a b d : Nat) (x : net «rabbi-akiva» a b d) : (d>0 ↔ b<a) ∧ (d=a ↔ b=0 ∨ a=0) := by
  unfold net at *
  grind

theorem classes (a b d q : Nat) (x : net «rabbi-akiva» a b d) (k : b≤a) (y : q+b=a) : q=d ∧ (d+d=q ↔ a=b) := by
  unfold net at *
  grind

end Talmud.InjuryExcessTest

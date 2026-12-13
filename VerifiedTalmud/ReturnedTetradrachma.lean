import VerifiedTalmud.Catalog

namespace Talmud.ReturnedTetradrachma
open Catalog
set_option autoImplicit false

def usage (p : Person) (b d : Nat) := p=«rabbi-pedat» ∧ (b+d=1)

theorem allocation (b d : Nat) (h : usage «rabbi-pedat» b d) : (b=1 ↔ d=0) ∧ ¬(b=1 ∧ d=1) := by
  unfold usage at *
  grind

theorem outstanding (b d : Nat) (x : usage «rabbi-pedat» b d) : 1-d=b ∧ (d=1 ↔ b=0) := by
  unfold usage at *
  grind

end Talmud.ReturnedTetradrachma

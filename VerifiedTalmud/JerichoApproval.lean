import VerifiedTalmud.Catalog

namespace Talmud.JerichoApproval
open Catalog
set_option autoImplicit false

def partition (p : Person) (a b : Nat) := p=«rabbi-meir» ∧ (a≤3 ∧ b≤3)

theorem sample (a b : Nat) (x : partition «rabbi-meir» a b) (y : 4≤a+b) : 0<a ∧ 0<b := by
  unfold partition at *
  grind

theorem almost (a b : Nat) (x : partition «rabbi-meir» a b) (y : a+b=5) : (a=3 ∧ b=2) ∨ (a=2 ∧ b=3) := by
  unfold partition at *
  grind

end Talmud.JerichoApproval

import VerifiedTalmud.Catalog

namespace Talmud.PacingIntervals
open Catalog
set_option autoImplicit false

def pace (a b : Nat) := (a≤10 ∧ b≤4 ∧ 4*a=10*b)

theorem overlap (a b : Nat) (x : pace a b) : (a=0 ∧ b=0) ∨ (a=5 ∧ b=2) ∨ (a=10 ∧ b=4) := by
  unfold pace at *
  omega

theorem remaining (a b : Nat) (x : pace a b) : pace (10-a) (4-b) ∧ 4*(10-a)=40-10*b := by
  unfold pace at *
  omega

end Talmud.PacingIntervals

import VerifiedTalmud.Catalog

namespace Talmud.CowifeIntervals
open Catalog
set_option autoImplicit false

def elapsed (speaker : Person) (self : Bool) (n : Nat) :=
  speaker = «rabbi-chiyya» ∧ (if self then 3 else 9) ≤ n

theorem gap (n : Nat) :
    elapsed «rabbi-chiyya» true n ∧ ¬elapsed «rabbi-chiyya» false n ↔
    3 ≤ n ∧ n < 9 := by
  simp [elapsed]

theorem transition (n d : Nat) (a : elapsed «rabbi-chiyya» true n)
    (u : ¬elapsed «rabbi-chiyya» false n) :
    elapsed «rabbi-chiyya» false (n+d) ↔ 9-n ≤ d := by
  simp [elapsed] at *
  omega

end Talmud.CowifeIntervals

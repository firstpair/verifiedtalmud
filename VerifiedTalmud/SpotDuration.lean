import VerifiedTalmud.Catalog

namespace Talmud.SpotDuration
open Catalog
set_option autoImplicit false

def duration (p : Person) (days : Nat) :=
  (if p = «rabbi-meir» then 40 else 80) ≤ days

theorem gap (days : Nat) :
    duration «rabbi-meir» days ∧ ¬duration «rabbi-yehudah-b-ilai» days ↔ 40 ≤ days ∧ days ≤ 79 := by
  simp [duration,show «rabbi-yehudah-b-ilai» ≠ «rabbi-meir» by decide]
  omega

theorem delay (days extra : Nat) (h : duration «rabbi-meir» days) :
    duration «rabbi-yehudah-b-ilai» (days + extra) ↔ 80-days ≤ extra := by
  simp [duration,show «rabbi-yehudah-b-ilai» ≠ «rabbi-meir» by decide]
  omega

end Talmud.SpotDuration

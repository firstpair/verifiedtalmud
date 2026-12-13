import VerifiedTalmud.Catalog

namespace Talmud.NursingWindows
open Catalog
set_option autoImplicit false

def ready (view : Person) (months advance : Nat) :=
  (if view = «rabbi-meir» then 24 else 18) ≤ months + advance

theorem range (m a : Nat) :
    ready «rabbi-yehudah-b-ilai» m a ∧ ¬ready «rabbi-meir» m a ↔ 18 ≤ m + a ∧ m + a < 24 := by
  simp [ready,show «rabbi-yehudah-b-ilai» ≠ «rabbi-meir» by decide]

theorem compromise (m : Nat) :
    ready «rabbi-yehudah-b-ilai» m 3 ∧ ¬ready «rabbi-meir» m 3 ↔ 15 ≤ m ∧ m ≤ 20 := by
  rw [range]
  omega

end Talmud.NursingWindows

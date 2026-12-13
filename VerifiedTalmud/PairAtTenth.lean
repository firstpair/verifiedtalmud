import VerifiedTalmud.Catalog

namespace Talmud.PairAtTenth
open Catalog
set_option autoImplicit false

def classified (p : Person) (start call sacred : Nat) :=
  p = «rava» ∧ (start = 9 ∨ start = 10) ∧
  start ≤ call ∧ call ≤ start+1 ∧ sacred = if call = 10 then 2 else 1

theorem ambiguous (a b c n : Nat)
    (x : classified «rava» a c n) (y : classified «rava» b c n)
    (d : a ≠ b) : c = 10 ∧ n = 2 := by
  unfold classified at *
  split at x <;> omega

theorem recover (a c : Nat) (x : classified «rava» a c 1) :
    (a = 9 ↔ c = 9) ∧ (a = 10 ↔ c = 11) := by
  unfold classified at x
  split at x <;> omega

end Talmud.PairAtTenth

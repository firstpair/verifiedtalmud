import VerifiedTalmud.Catalog

namespace Talmud.AttendantPlace
open Catalog
set_option autoImplicit false

def permitted (p : Person) (places : Nat) :=
  (p = «rabbi-yehudah-b-ilai» ∧ places ≤ 1) ∨ (p = «shimon-bar-yochai» ∧ places ≤ 2)

theorem extra (n : Nat) : (permitted «shimon-bar-yochai» n ∧ ¬permitted «rabbi-yehudah-b-ilai» n) ↔ n=2 := by
  have distinct : «rabbi-yehudah-b-ilai» ≠ «shimon-bar-yochai» := by decide
  unfold permitted at *
  grind

theorem move (n : Nat) : (permitted «rabbi-yehudah-b-ilai» n ∧ ¬permitted «rabbi-yehudah-b-ilai» (n+1)) ↔ n=1 := by
  have distinct : «rabbi-yehudah-b-ilai» ≠ «shimon-bar-yochai» := by decide
  unfold permitted at *
  grind

end Talmud.AttendantPlace

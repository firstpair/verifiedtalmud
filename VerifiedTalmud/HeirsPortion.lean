import VerifiedTalmud.Catalog

namespace Talmud.HeirsPortion
open Catalog
set_option autoImplicit false

def charge (p : Person) (h x y : Nat) := (p=«rabbi-yehudah-b-ilai» ∧ x=2*h ∧ y=0) ∨ (p=«shimon-bar-yochai» ∧ y=2*h ∧ x=0)

theorem fixed (p : Person) (h x y : Nat) (a : charge p h x y) : x+y=2*h ∧ (x=0 ∨ y=0) ∧ (p=«rabbi-yehudah-b-ilai» ∨ p=«shimon-bar-yochai») := by
  have distinct : «rabbi-yehudah-b-ilai» ≠ «shimon-bar-yochai» := by decide
  unfold charge at *
  grind

theorem identify (p : Person) (h x y : Nat) (a : charge p h x y) (x1 : 0<h) : (x>y ↔ p=«rabbi-yehudah-b-ilai») ∧ (y>x ↔ p=«shimon-bar-yochai») := by
  have distinct : «rabbi-yehudah-b-ilai» ≠ «shimon-bar-yochai» := by decide
  unfold charge at *
  grind

end Talmud.HeirsPortion

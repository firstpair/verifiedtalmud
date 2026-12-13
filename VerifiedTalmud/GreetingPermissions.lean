import VerifiedTalmud.Catalog

namespace Talmud.GreetingPermissions
open Catalog
set_option autoImplicit false

def greet (p : Person) (r : Nat) (b m : Prop) := (p=«rabbi-meir» ∧ ((b ∧ 1≤r) ∨ 2≤r)) ∨ (p=«rabbi-yehudah-b-ilai» ∧ ((b ∧ (m ∨ 1≤r)) ∨ (m ∧ 1≤r) ∨ 2≤r))

theorem extra (r : Nat) (b m : Prop) : (greet «rabbi-yehudah-b-ilai» r b m ∧ ¬ greet «rabbi-meir» r b m) ↔ m ∧ ((b ∧ r=0) ∨ (¬b ∧ r=1)) := by
  have distinct : «rabbi-meir» ≠ «rabbi-yehudah-b-ilai» := by decide
  unfold greet at *
  grind

theorem threshold (r : Nat) : greet «rabbi-yehudah-b-ilai» r False True ↔ greet «rabbi-meir» r True False := by
  have distinct : «rabbi-meir» ≠ «rabbi-yehudah-b-ilai» := by decide
  unfold greet at *
  grind

end Talmud.GreetingPermissions

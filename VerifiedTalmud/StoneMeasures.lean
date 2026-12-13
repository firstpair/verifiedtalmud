import VerifiedTalmud.Catalog

namespace Talmud.StoneMeasures
open Catalog
set_option autoImplicit false

def volume (p : Person) (n e t : Nat) := p=«rabbi-meir» ∧ t=3*n ∨ p=«rabbi-yehudah-b-ilai» ∧ t=3*e

theorem ratio (n e a b : Nat) (x : volume «rabbi-meir» n e a) (y : volume «rabbi-yehudah-b-ilai» n e b) : (a<b ↔ n<e) ∧ (a=b ↔ n=e) := by
  have distinct : «rabbi-meir» ≠ «rabbi-yehudah-b-ilai» := by decide
  unfold volume at *
  grind

theorem difference (n e a b : Nat) (x : volume «rabbi-meir» n e a) (y : volume «rabbi-yehudah-b-ilai» n e b) : b-a=3*(e-n) := by
  have distinct : «rabbi-meir» ≠ «rabbi-yehudah-b-ilai» := by decide
  unfold volume at *
  grind

end Talmud.StoneMeasures

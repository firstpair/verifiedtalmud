import VerifiedTalmud.Catalog

namespace Talmud.InvertedBulks
open Catalog
set_option autoImplicit false

def amount (p : Person) (o e x : Nat) (r : Prop) := (p=«rabbi-meir» ∧ ((r ∧ e≤x) ∨ (¬r ∧ o≤x))) ∨ (p=«rabbi-yehudah-b-ilai» ∧ ((r ∧ o≤x) ∨ (¬r ∧ e≤x)))

theorem gap (o e x : Nat) : (amount «rabbi-meir» o e x False ∧ ¬amount «rabbi-meir» o e x True) ↔ o≤x ∧ x<e := by
  have distinct : «rabbi-meir» ≠ «rabbi-yehudah-b-ilai» := by decide
  unfold amount at *
  grind

theorem symmetry (o e x : Nat) (r : Prop) : (amount «rabbi-meir» o e x r ↔ amount «rabbi-yehudah-b-ilai» o e x (¬r)) ∧ (amount «rabbi-yehudah-b-ilai» o e x r ↔ amount «rabbi-meir» o e x (¬r)) := by
  have distinct : «rabbi-meir» ≠ «rabbi-yehudah-b-ilai» := by decide
  unfold amount at *
  grind

end Talmud.InvertedBulks

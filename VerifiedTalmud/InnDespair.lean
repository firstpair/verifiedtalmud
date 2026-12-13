import VerifiedTalmud.Catalog

namespace Talmud.InnDespair
open Catalog
set_option autoImplicit false

def inference (p : Person) (k n m : Prop) := p=«rav-nachman-b-yaakov» ∧ ((k ∧ n) ∨ m)

theorem contrast (k n : Prop) : inference «rav-nachman-b-yaakov» k n True ∧ ¬inference «rav-nachman-b-yaakov» k n False ↔ ¬k ∨ ¬n := by
  unfold inference at *
  grind

theorem alternative (k n m : Prop) (x : inference «rav-nachman-b-yaakov» k n m) : ¬m → k ∧ n ∧ inference «rav-nachman-b-yaakov» k n False := by
  unfold inference at *
  grind

end Talmud.InnDespair

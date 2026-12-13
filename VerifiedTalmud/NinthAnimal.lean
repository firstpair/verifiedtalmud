import VerifiedTalmud.Catalog

namespace Talmud.NinthAnimal
open Catalog
set_option autoImplicit false

def extra (p : Person) (i : Nat) (mistake : Prop) := (i=9 ∨ i=11) ∧ ((p=«rav-nachman-b-yaakov» ∧ mistake) ∨ p=«rav-chisda»)

theorem test (i : Nat) (m : Prop) : extra «rav-chisda» i m ∧ ¬extra «rav-nachman-b-yaakov» i m ↔ (i=9 ∨ i=11) ∧ ¬m := by
  have distinct : «rav-nachman-b-yaakov» ≠ «rav-chisda» := by decide
  unfold extra at *
  grind

theorem mirror (i j : Nat) (m : Prop) (a : i+j=20) : extra «rav-nachman-b-yaakov» i m ↔ extra «rav-nachman-b-yaakov» j m := by
  have distinct : «rav-nachman-b-yaakov» ≠ «rav-chisda» := by decide
  unfold extra at *
  grind

end Talmud.NinthAnimal

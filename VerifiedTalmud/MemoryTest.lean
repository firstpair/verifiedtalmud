import VerifiedTalmud.Catalog

namespace Talmud.MemoryTest
open Catalog
set_option autoImplicit false

def record (p : Person) (w m : Prop) := w ∧ (p=«rabbi-yochanan-b-napacha» ∨ p=«rav-huna» ∧ m)

theorem split (w m : Prop) : (record «rabbi-yochanan-b-napacha» w m ∧ ¬record «rav-huna» w m) ↔ w ∧ ¬m := by
  have distinct : «rabbi-yochanan-b-napacha» ≠ «rav-huna» := by decide
  unfold record at *
  grind

theorem loss (w : Prop) : (record «rabbi-yochanan-b-napacha» w False ∧ record «rav-huna» w True ∧ ¬record «rav-huna» w False) ↔ w := by
  have distinct : «rabbi-yochanan-b-napacha» ≠ «rav-huna» := by decide
  unfold record at *
  grind

end Talmud.MemoryTest

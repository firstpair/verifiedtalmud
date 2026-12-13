import VerifiedTalmud.Catalog

namespace Talmud.MaidDocument
open Catalog
set_option autoImplicit false

def writer (p : Person) (m : Prop) := (p=«rav-huna» ∧ m) ∨ (p=«rav-chisda» ∧ ¬m)

theorem divide (m : Prop) : writer «rav-huna» m ↔ ¬writer «rav-chisda» m := by
  have distinct : «rav-huna» ≠ «rav-chisda» := by decide
  unfold writer at *
  grind

theorem analogy (m : Prop) (h : writer «rav-chisda» m) (a : Prop) (k : a → m) : ¬a ∧ ¬writer «rav-huna» m := by
  have distinct : «rav-huna» ≠ «rav-chisda» := by decide
  unfold writer at *
  grind

end Talmud.MaidDocument

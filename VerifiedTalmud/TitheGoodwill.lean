import VerifiedTalmud.Catalog

namespace Talmud.TitheGoodwill
open Catalog
set_option autoImplicit false

def recipient (p : Person) (f o t : Nat) := p=«rabbi-abahu» ∧ t=f ∨ p=«rav-zera» ∧ t=o

theorem coincide (f o t : Nat) (x : recipient «rabbi-abahu» f o t) (y : recipient «rav-zera» f o t) : f=o := by
  have distinct : «rabbi-abahu» ≠ «rav-zera» := by decide
  unfold recipient at *
  grind

theorem contrast (f o : Nat) (h : f≠o) : recipient «rabbi-abahu» f o f ∧ recipient «rav-zera» f o o ∧ ¬ recipient «rav-zera» f o f := by
  have distinct : «rabbi-abahu» ≠ «rav-zera» := by decide
  unfold recipient at *
  grind

end Talmud.TitheGoodwill

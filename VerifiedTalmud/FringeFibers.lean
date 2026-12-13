import VerifiedTalmud.Catalog

namespace Talmud.FringeFibers
open Catalog
set_option autoImplicit false

def fit (p : Person) (w l s : Prop) := p=«rava» ∧ (w ∨ l ∨ s)

theorem universal (w l : Prop) : (fit «rava» w l True ∧ fit «rava» w l False) ↔ w ∨ l := by
  unfold fit at *
  grind

theorem sensitive (w l s : Prop) (h : fit «rava» w l s) : ¬fit «rava» w l False ↔ s ∧ ¬w ∧ ¬l := by
  unfold fit at *
  grind

end Talmud.FringeFibers

import VerifiedTalmud.Catalog

namespace Talmud.ConstantPraise
open Catalog
set_option autoImplicit false

def praise (p : Person) (f a d : Prop) := p=«rabbi-levi» ∧ ((a ↔ f) ∧ d)

theorem contrast (f a d : Prop) (x : praise «rabbi-levi» f a d) : (¬(a ↔ d) ↔ ¬f) ∧ (a → d) := by
  unfold praise at *
  grind

theorem fixed (d : Prop) : (praise «rabbi-levi» True True d ∧ praise «rabbi-levi» False False d) ↔ d := by
  unfold praise at *
  grind

end Talmud.ConstantPraise

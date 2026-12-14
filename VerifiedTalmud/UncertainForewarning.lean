import VerifiedTalmud.Catalog

namespace Talmud.UncertainForewarning
open Catalog
set_option autoImplicit false

def account (p : Person) (f c l : Prop) := p=«rava» ∧ ((c ↔ f) ∧ (l ↔ c))

theorem split (f c l u v : Prop) (x : account «rava» f c l) (y : account «rava» (¬f) u v) : (l ↔ ¬v) ∧ (c ↔ ¬u) := by
  unfold account at *
  grind

theorem diagnostic (f c l : Prop) (x : account «rava» f c l) (h : ¬l) : ¬f ∧ ¬c ∧ ¬(account «rava» f True l) := by
  unfold account at *
  grind

end Talmud.UncertainForewarning

import VerifiedTalmud.Catalog

namespace Talmud.RendingComparison
open Catalog
set_option autoImplicit false

def comparison (p : Person) (g f x y : Prop) := p=«rav-chisda» ∧ (¬g ∧ f ∧ (x ↔ ¬g) ∧ (y ↔ ¬f))

theorem separate (g f x y : Prop) (h : comparison «rav-chisda» g f x y) : x ∧ ¬y ∧ ¬(x → y) := by
  unfold comparison at *
  grind

theorem condition (g f x y : Prop) (h : comparison «rav-chisda» g f x y) (z : Prop) : ((x → y ∨ z) ↔ z) := by
  unfold comparison at *
  grind

end Talmud.RendingComparison

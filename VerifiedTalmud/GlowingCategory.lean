import VerifiedTalmud.Catalog

namespace Talmud.GlowingCategory
open Catalog
set_option autoImplicit false

def selected (p : Person) (c f : Prop) := p=«rav-sheshet» ∧ c ∧ f

theorem separate (c f : Prop) (x : c ∨ f) : ¬selected «rav-sheshet» c f ↔ (c ↔ ¬f) := by
  unfold selected at *
  grind

theorem boundary (c : Prop) : selected «rav-sheshet» c True ∧ ¬selected «rav-sheshet» c False ↔ c := by
  unfold selected at *
  grind

end Talmud.GlowingCategory

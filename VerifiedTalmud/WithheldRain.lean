import VerifiedTalmud.Catalog

namespace Talmud.WithheldRain
open Catalog
set_option autoImplicit false

def reading (p : Person) (r t g : Prop) := p=«rav-ketina» ∧ (r → t) ∨ p=«rabbi-ammi» ∧ (r → g)

theorem joint (r t g : Prop) (x : reading «rav-ketina» r t g) (h : reading «rabbi-ammi» r t g) (k : r) : t ∧ g := by
  have distinct : «rav-ketina» ≠ «rabbi-ammi» := by decide
  unfold reading at *
  grind

theorem discriminate (r t g : Prop) : (reading «rav-ketina» r t g ∧ ¬reading «rabbi-ammi» r t g) ↔ r ∧ t ∧ ¬g := by
  have distinct : «rav-ketina» ≠ «rabbi-ammi» := by decide
  unfold reading at *
  grind

end Talmud.WithheldRain

import VerifiedTalmud.Catalog

namespace Talmud.TitheDistribution
open Catalog
set_option autoImplicit false

def reading (p : Person) (h d a : Prop) := p=«rava» ∧ (d ↔ h) ∧ (a ↔ ¬d)

theorem derive (h d a : Prop) (x : reading «rava» h d a) : (a ↔ ¬h) ∧ (a ∨ h) := by
  unfold reading at *
  grind

theorem invert (h d a : Prop) (x : reading «rava» h d a) : reading «rava» (¬h) (¬d) (¬a) ∧ ¬reading «rava» (¬h) d a := by
  unfold reading at *
  grind

end Talmud.TitheDistribution

import VerifiedTalmud.Catalog

namespace Talmud.MinorBenefit
open Catalog
set_option autoImplicit false

def court (p : Person) (b h : Prop) := p=«rav-huna» ∧ b ∧ ¬h

theorem exclusion (b h : Prop) (a : court «rav-huna» b h) : ¬(b → h) ∧ ¬court «rav-huna» h b := by
  unfold court at *
  grind

theorem analogy (b h : Prop) (a : court «rav-huna» b h) (d : Prop) : ((d → h) ↔ ¬d) := by
  unfold court at *
  grind

end Talmud.MinorBenefit

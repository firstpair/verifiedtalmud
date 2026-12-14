import VerifiedTalmud.Catalog

namespace Talmud.SightAndAppearance
open Catalog
set_option autoImplicit false

def reading (p : Person) (b i m g d : Prop) := p=«rava» ∧ ((d ↔ b ∨ i ∨ m ∨ g))

theorem beyond (b i m g d : Prop) (h : reading «rava» b i m g d) (k : ¬b) (l : ¬i) : (d ↔ m ∨ g) := by
  unfold reading at *
  grind

theorem lastClause (b i m g d : Prop) (h : reading «rava» b i m g d) : (d ∧ ¬(b ∨ i ∨ m) ↔ g ∧ ¬b ∧ ¬i ∧ ¬m) := by
  unfold reading at *
  grind

end Talmud.SightAndAppearance

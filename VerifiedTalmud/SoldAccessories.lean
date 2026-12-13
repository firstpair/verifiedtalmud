import VerifiedTalmud.Catalog

namespace Talmud.SoldAccessories
open Catalog
set_option autoImplicit false

def sale (p : Person) (i s a : Prop) := p=«abaye» ∧ ((i ∧ s → a))

theorem omission (i s a : Prop) (h : sale «abaye» i s a) (x : s) (k : ¬a) : ¬i ∧ sale «abaye» False s a := by
  unfold sale at *
  grind

theorem contrast (i s a b : Prop) (h : sale «abaye» i s a) (k : s) (y : sale «abaye» b s False) (v : i) : a ∧ ¬b ∧ ¬(i ↔ b) := by
  unfold sale at *
  grind

end Talmud.SoldAccessories

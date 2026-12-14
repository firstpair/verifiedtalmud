import VerifiedTalmud.Catalog

namespace Talmud.PublicReputation
open Catalog
set_option autoImplicit false

def reading (p : Person) (i o c k : Prop) := p=«rava» ∧ ((i → o) ∧ (c → k))

theorem counter (k : Prop) : reading «rava» True True False k ∧ ¬reading «rava» True False False k := by
  unfold reading at *
  grind

theorem ordinary (i o c k : Prop) (h : reading «rava» i o c k) (l : i) (m : ¬k) : o ∧ ¬c ∧ ¬(o → c) := by
  unfold reading at *
  grind

end Talmud.PublicReputation

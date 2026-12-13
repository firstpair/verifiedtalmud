import VerifiedTalmud.Catalog

namespace Talmud.CornerDomain
open Catalog
set_option autoImplicit false

def reading (p : Person) (a o f : Nat) := p=«abaye» ∧ (a=o ∧ f<o)

theorem shift (a o f : Nat) (x : reading «abaye» a o f) (y : o<17) : f<a ∧ a<17 := by
  unfold reading at *
  grind

theorem separation (a o f : Nat) (x : reading «abaye» a o f) (y : o=15) (z : f=13) : a-f=2 ∧ 17-a=a-f := by
  unfold reading at *
  grind

end Talmud.CornerDomain

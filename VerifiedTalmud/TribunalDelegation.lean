import VerifiedTalmud.Catalog

namespace Talmud.TribunalDelegation
open Catalog
set_option autoImplicit false

def panel (p : Person) (c a : Nat) := p=«rabbi-akiva» ∧ (c=23 ∧ a=71)

theorem composition (c a : Nat) (x : panel «rabbi-akiva» c a) : 3*c+2=a ∧ a<4*c := by
  unfold panel at *
  grind

theorem quorum (c a n : Nat) (x : panel «rabbi-akiva» c a) (h : n<c) : n+c+c<a ∧ a-n>2*c := by
  unfold panel at *
  grind

end Talmud.TribunalDelegation

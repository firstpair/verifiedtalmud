import VerifiedTalmud.Catalog

namespace Talmud.PepperMill
open Catalog
set_option autoImplicit false

def places (l s u : Nat) := l<s ∧ s<u ∧ 0<l ∧ u≤3

theorem unique (l s u : Nat) (h : places l s u) : l=1 ∧ s=2 ∧ u=3 := by
  unfold places at *
  grind

theorem exchange (l s u : Nat) (h : places l s u) : ¬places s l u ∧ ¬places l u s ∧ ¬places u s l := by
  unfold places at *
  grind

end Talmud.PepperMill

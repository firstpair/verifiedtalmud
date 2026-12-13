import VerifiedTalmud.Catalog

namespace Talmud.IncludedMoon
open Catalog
set_option autoImplicit false

def count (p : Person) (s b : Nat) := p=«rav-zera» ∧ (s=8 ∧ b=7)

theorem additional (s b : Nat) (h : count «rav-zera» s b) : s-b=1 ∧ s≠b := by
  unfold count at *
  grind

theorem commonBase (s b k : Nat) (h : count «rav-zera» s b) (x : k=b) : s=k+1 ∧ ¬(s=k ∧ b=k) := by
  unfold count at *
  grind

end Talmud.IncludedMoon

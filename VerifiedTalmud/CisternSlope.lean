import VerifiedTalmud.Catalog

namespace Talmud.CisternSlope
open Catalog
set_option autoImplicit false

def spacing (p : Person) (a b : Nat) := p=«shimon-bar-yochai» ∧ (a+25≤b ∨ b+25≤a)

theorem symmetric (a b : Nat) (h : spacing «shimon-bar-yochai» a b) : spacing «shimon-bar-yochai» b a ∧ a≠b := by
  unfold spacing at *
  grind

theorem boundary (a b : Nat) (k : a≤b) (h : ¬spacing «shimon-bar-yochai» a b) (j : spacing «shimon-bar-yochai» a (b+1)) : b=a+24 := by
  unfold spacing at *
  grind

end Talmud.CisternSlope

import VerifiedTalmud.Catalog

namespace Talmud.ErasureOrder
open Catalog
set_option autoImplicit false

def order (p : Person) (m e d : Nat) := p=«shimon-bar-yochai» ∧ (m<e ∧ d=e+1)

theorem contrast (m e d : Nat) (h : order «shimon-bar-yochai» m e d) : m<d ∧ ¬(e<d ∧ d<m) := by
  unfold order at *
  grind

theorem adjacent (m e d : Nat) (h : order «shimon-bar-yochai» m e d) (x : Nat) (j : x<d) : x≤e ∧ (x=e ∨ x<e) := by
  unfold order at *
  grind

end Talmud.ErasureOrder

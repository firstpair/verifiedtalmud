import VerifiedTalmud.Catalog

namespace Talmud.PairedBread
open Catalog
set_option autoImplicit false

def count (b s n : Nat) := b≤1 ∧ s≤1 ∧ 1≤b+s ∧ n=3+b+s

theorem four (b s n : Nat) (h : count b s n) : n=4 ↔ b≠s := by
  unfold count at *
  grind

theorem five (b s n : Nat) (h : count b s n) : (n=5 ↔ b=1 ∧ s=1) ∧ 4≤n ∧ n≤5 := by
  unfold count at *
  grind

end Talmud.PairedBread

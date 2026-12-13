import VerifiedTalmud.Catalog

namespace Talmud.ThreadBreaks
open Catalog
set_option autoImplicit false

def ledger (p : Person) (b u : Nat) := p=«rabbi-pinchas» ∧ (u≤b ∧ b≤u+1)

theorem secondBreak (b u : Nat) (x : ledger «rabbi-pinchas» b u) (h : 2≤b) : 1≤u ∧ u≥b-1 := by
  unfold ledger at *
  grind

theorem interval (b u c v : Nat) (x : ledger «rabbi-pinchas» b u) (y : ledger «rabbi-pinchas» c v) (h : b+2≤c) : u<v ∧ c-b-1≤v-u := by
  unfold ledger at *
  grind

end Talmud.ThreadBreaks

import VerifiedTalmud.Catalog

namespace Talmud.SharedWallSearch
open Catalog
set_option autoImplicit false

def remainder (d l r x : Nat) := (x=d-(l+r))

theorem unreachable (d l r x : Nat) (h : remainder d l r x) : (0<x ↔ l+r<d) ∧ (x=0 ↔ d≤l+r) := by
  unfold remainder at *
  grind

theorem extend (d l r x y k : Nat) (h : remainder d l r x) (g : remainder d (l+k) r y) : y=x-k ∧ x-y=min k x := by
  unfold remainder at *
  grind

end Talmud.SharedWallSearch

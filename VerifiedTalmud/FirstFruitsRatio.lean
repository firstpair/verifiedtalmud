import VerifiedTalmud.Catalog

namespace Talmud.FirstFruitsRatio
open Catalog
set_option autoImplicit false

def mixture (h t : Nat) := (h>0 ∧ 101*h≤t)

theorem ratio (h t : Nat) (x : mixture h t) : h<t ∧ 100*h≤t-h := by
  unfold mixture at *
  grind

theorem boundary (h t k : Nat) (x : mixture h t) : (mixture h (t-k) ↔ k≤t-101*h) := by
  unfold mixture at *
  grind

end Talmud.FirstFruitsRatio

import VerifiedTalmud.Catalog

namespace Talmud.ThreeFingerMargin
open Catalog
set_option autoImplicit false

def margin (l r c : Nat) := (3≤l ∧ 3≤r ∧ c=l+r)

theorem width (l r c : Nat) (h : margin l r c) : 6≤c ∧ (c=6 → l=r) := by
  unfold margin at *
  grind

theorem asymmetric (l r c : Nat) (h : margin l r c) : c-6=(l-3)+(r-3) ∧ (l>3 → c>6) := by
  unfold margin at *
  grind

end Talmud.ThreeFingerMargin

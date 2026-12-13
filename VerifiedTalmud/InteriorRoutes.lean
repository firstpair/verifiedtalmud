import VerifiedTalmud.Catalog

namespace Talmud.InteriorRoutes
open Catalog
set_option autoImplicit false

def route (p : Person) (l t x : Nat) := p=«rabbi-meir» ∧ x<l ∨ p=«rabbi-yose-b-chalafta» ∧ t<x

theorem separate (l t x : Nat) (h : l≤t) : ¬(route «rabbi-meir» l t x ∧ route «rabbi-yose-b-chalafta» l t x) := by
  have distinct : «rabbi-meir» ≠ «rabbi-yose-b-chalafta» := by decide
  unfold route at *
  grind

theorem distance (l t x y : Nat) (a : route «rabbi-meir» l t x) (b : route «rabbi-yose-b-chalafta» l t y) (h : l≤t) : 2+(t-l)≤y-x ∧ x<y := by
  have distinct : «rabbi-meir» ≠ «rabbi-yose-b-chalafta» := by decide
  unfold route at *
  grind

end Talmud.InteriorRoutes

import VerifiedTalmud.Catalog

namespace Talmud.SeverityOrder
open Catalog
set_option autoImplicit false

def ranking (t u : Nat) := (t<u ∨ u<t)

theorem select (t u : Nat) (h : ranking t u) : (t<u ↔ ¬u<t) ∧ t≠u := by
  unfold ranking at *
  grind

theorem reversal (t u : Nat) (h : ranking t u) : ranking u t ∧ ¬(t<u ↔ u<t) := by
  unfold ranking at *
  grind

end Talmud.SeverityOrder

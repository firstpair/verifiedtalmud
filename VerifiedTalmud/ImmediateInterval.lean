import VerifiedTalmud.Catalog

namespace Talmud.ImmediateInterval
open Catalog
set_option autoImplicit false

/- Compare the abstract window attributed to Rav Huna with
   a hypothetical additional time cost. No physical duration assigned. -/
def fits (via : Person) (window elapsed cost : Nat) :=
  via = «rav-huna» ∧ elapsed + cost ≤ window

theorem missed (w t k : Nat) :
    fits «rav-huna» w t 0 ∧ ¬fits «rav-huna» w t k ↔
    t ≤ w ∧ w-t < k := by
  simp [fits]
  omega

theorem abolishes (w k : Nat) :
    (∀ t, ¬fits «rav-huna» w t k) ↔ w < k := by
  constructor
  · intro h
    have := h 0
    simp [fits] at this
    exact this
  · intro h t
    simp [fits]
    omega

theorem boundary (w k : Nat) (h : k ≤ w) :
    fits «rav-huna» w (w-k) k ∧ ¬fits «rav-huna» w (w-k+1) k := by
  simp [fits]
  omega

end Talmud.ImmediateInterval

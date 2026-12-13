import VerifiedTalmud.Catalog

namespace Talmud.ReducedLibations
open Catalog

/- SOURCE: Zevachim 110a:2–4.
MODELING: Use positive integral subdivisions of a log. Rava reasons conditionally on the vessel designation having no binding effect. Test only the two smaller quantities named in the descending examples. -/

def fits (p : Person) (u original take : Nat) :=
  p = rava ∧ take < original ∧ (take = 4*u ∨ take = 3*u)

theorem middle (u t : Nat) (pos : 0 < u) :
    fits rava u (4*u) t ↔ t = 3*u := by
  simp [fits]
  <;> omega

theorem chain (u x y : Nat) (pos : 0 < u) :
    (fits rava u (6*u) x ∧ fits rava u x y) ↔ x = 4*u ∧ y = 3*u := by
  simp [fits]
  <;> omega

theorem shortfall (u n k : Nat) (h : 0 < k) (hu : 0 < u) :
    ¬ fits rava u n (3*u-k) := by
  simp [fits]
  <;> omega

end Talmud.ReducedLibations

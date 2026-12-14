import VerifiedTalmud.Catalog

namespace Talmud.DistinctOfferingClauses
open Catalog
set_option autoImplicit false

def reading (a b : Prop) := ((a ∨ b) ∧ ¬(a ∧ b))

theorem assign (a b : Prop) (h : reading a b) (x : ¬b) : a ∧ ¬reading a True := by
  unfold reading at *
  grind

theorem alternatives : reading True False ∧ reading False True := by
  unfold reading at *
  grind

end Talmud.DistinctOfferingClauses

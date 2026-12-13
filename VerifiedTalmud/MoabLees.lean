import VerifiedTalmud.Catalog

namespace Talmud.MoabLees
open Catalog
set_option autoImplicit false

def analogy (e s t r : Prop) := ((¬e ∧ s → t) ∧ (t → r))

theorem settled (e s t r : Prop) (h : analogy e s t r) (a : ¬e) (b : s) : t ∧ r := by
  unfold analogy at *
  grind

theorem asymmetry : analogy True False False True ∧ analogy True False False False := by
  unfold analogy at *
  grind

end Talmud.MoabLees

import VerifiedTalmud.Catalog

namespace Talmud.ProspectiveSense
open Catalog
set_option autoImplicit false

def capacity (p : Person) (f u r : Prop) := p=«rebbi-benjamin-b-levi» ∧ ((f → u) ∧ (r → f))

theorem past (f u r : Prop) (x : capacity «rebbi-benjamin-b-levi» f u r) : (r → u) ∧ (¬u → ¬r) := by
  unfold capacity at *
  grind

theorem gap (f u : Prop) : (capacity «rebbi-benjamin-b-levi» f u False ∧ ¬capacity «rebbi-benjamin-b-levi» f u True) ↔ ¬f := by
  unfold capacity at *
  grind

end Talmud.ProspectiveSense

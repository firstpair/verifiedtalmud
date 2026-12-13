import VerifiedTalmud.Catalog

namespace Talmud.SalvageCredit
open Catalog
set_option autoImplicit false

def damages (v c d : Nat) := (c≤v ∧ d=v-c)

theorem restore (v c d : Nat) (h : damages v c d) : d+c=v ∧ (d=v ↔ c=0) := by
  unfold damages at *
  grind

theorem compare (v c d e f : Nat) (x : damages v c d) (y : damages v e f) : d-f=e-c ∧ (c<e ↔ f<d) := by
  unfold damages at *
  grind

end Talmud.SalvageCredit

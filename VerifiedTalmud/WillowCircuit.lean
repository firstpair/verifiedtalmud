import VerifiedTalmud.Catalog

namespace Talmud.WillowCircuit
open Catalog
set_option autoImplicit false

def circuit (n t : Nat) := (0<n ∧ t=n-1+7)

theorem surplus (n t : Nat) (h : circuit n t) : t=n+6 ∧ 7≤t := by
  unfold circuit at *
  grind

theorem majority (n t : Nat) (h : circuit n t) : (t<14 ↔ n≤7) ∧ (n=7 → t=13) := by
  unfold circuit at *
  grind

end Talmud.WillowCircuit

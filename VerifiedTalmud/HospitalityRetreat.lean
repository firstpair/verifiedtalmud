import VerifiedTalmud.Catalog

namespace Talmud.HospitalityRetreat
open Catalog
set_option autoImplicit false

def encounter (p : Person) (s a r : Nat) := p=«abraham» ∧ (s<a ∧ a<r)

theorem sequence (s a r : Nat) (h : encounter «abraham» s a r) : r≥s+2 ∧ ¬encounter «abraham» r a s := by
  unfold encounter at *
  grind

theorem possible (s r : Nat) : (∃ a, encounter «abraham» s a r) ↔ r≥s+2 := by
  unfold encounter at *
  grind

end Talmud.HospitalityRetreat

import VerifiedTalmud.Catalog

namespace Talmud.FamilyCourt
open Catalog
set_option autoImplicit false

def service (k d v : Nat) := (k≤d ∧ k≤v ∧ v<d)

theorem interval (k d v : Nat) (x : service k d v) : k<d ∧ 1≤d-k ∧ ¬service k d d := by
  unfold service at *
  grind

theorem deferral (k d v t : Nat) (x : service k d v) : service k (d+t) v ∧ (service k d (v+t) ↔ t<d-v) := by
  unfold service at *
  grind

end Talmud.FamilyCourt

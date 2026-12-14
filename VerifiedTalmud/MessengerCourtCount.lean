import VerifiedTalmud.Catalog

namespace Talmud.MessengerCourtCount
open Catalog
set_option autoImplicit false

def enough (n : Nat) (j : Prop) := (n≥3 ∨ (j ∧ n≥2))

theorem gap (n : Nat) : (enough n True ∧ ¬enough n False) ↔ n=2 := by
  unfold enough at *
  grind

theorem robust (n : Nat) (j : Prop) (k : enough n j) : n≥2 ∧ enough (n+1) False := by
  unfold enough at *
  grind

end Talmud.MessengerCourtCount

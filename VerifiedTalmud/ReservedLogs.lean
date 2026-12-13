import VerifiedTalmud.Catalog

namespace Talmud.ReservedLogs
open Catalog
set_option autoImplicit false

def reserve (p : Person) (b d : Nat) := p=«rabbi-meir» ∧ d+2*b+10*b+9*b≤100*b

theorem bound (b d : Nat) : reserve «rabbi-meir» b d ↔ d≤79*b := by
  unfold reserve at *
  grind

theorem margin (b d k : Nat) (a : reserve «rabbi-meir» b d) : reserve «rabbi-meir» b (d+k) ↔ k≤79*b-d := by
  unfold reserve at *
  grind

end Talmud.ReservedLogs

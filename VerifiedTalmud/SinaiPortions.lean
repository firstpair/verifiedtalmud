import VerifiedTalmud.Catalog

namespace Talmud.SinaiPortions
open Catalog
set_option autoImplicit false

def quarterLogs (p : Person) (t n o : Nat) := p=«rabbi-elazar-b-azaryah» ∧ (o=2*t ∧ n=o)

theorem balance (t n o : Nat) (h : quarterLogs «rabbi-elazar-b-azaryah» t n o) : n=2*t ∧ n+t=3*t := by
  unfold quarterLogs at *
  grind

theorem parity (t n o : Nat) (h : quarterLogs «rabbi-elazar-b-azaryah» t n o) : (n=t ↔ t=0) ∧ ¬∃ k : Nat, n=2*k+1 := by
  unfold quarterLogs at *
  grind

end Talmud.SinaiPortions

import VerifiedTalmud.Catalog

namespace Talmud.FlatteryChain
open Catalog
set_option autoImplicit false

def prefer (a b : Nat) := (4+a>2+b)

theorem margin (a b : Nat) : prefer a b ↔ b≤a+1 := by
  unfold prefer at *
  grind

theorem tie (a b : Nat) (h : ¬prefer a b) : b≥2 ∧ (4+a=2+b ↔ b=a+2) := by
  unfold prefer at *
  grind

end Talmud.FlatteryChain

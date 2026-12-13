import VerifiedTalmud.Catalog

namespace Talmud.NatanRecovery
open Catalog
set_option autoImplicit false

def transfer (p : Person) (a b : Nat) := if p=«rabbi-natan-habavli» then min a b else 0

theorem exhaust (a b : Nat) : transfer «rabbi-natan-habavli» a b=a ↔ a≤b := by
  simp [transfer]
  omega

theorem residual (a b : Nat) : a-transfer «rabbi-natan-habavli» a b + (b-transfer «rabbi-natan-habavli» a b)=a-b+(b-a) := by
  simp [transfer]
  omega

end Talmud.NatanRecovery

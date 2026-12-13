import VerifiedTalmud.NatanRecovery
import VerifiedTalmud.Catalog

namespace Talmud.DirectOffset
open Catalog
set_option autoImplicit false

def offset (p : Person) (a b c : Nat) := NatanRecovery.transfer p (NatanRecovery.transfer p a b) c

theorem chain (a b c : Nat) : offset «rabbi-natan-habavli» a b c=offset «rabbi-natan-habavli» c b a := by
  simp [offset,NatanRecovery.transfer]
  omega

theorem full (a b c : Nat) : offset «rabbi-natan-habavli» a b c=c ↔ c≤a ∧ c≤b := by
  simp [offset,NatanRecovery.transfer]
  omega

end Talmud.DirectOffset

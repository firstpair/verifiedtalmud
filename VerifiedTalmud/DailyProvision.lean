import VerifiedTalmud.Catalog

namespace Talmud.DailyProvision
open Catalog
set_option autoImplicit false

def visits (p : Person) (y d a : Nat) := p=«shimon-bar-yochai» ∧ (0<y ∧ y≤d ∧ a=y)

theorem increase (y d a : Nat) (h : visits «shimon-bar-yochai» y d a) : (a<d ↔ y<d) ∧ a+(d-y)=d := by
  unfold visits at *
  grind

theorem blocks (y d a : Nat) (h : visits «shimon-bar-yochai» y d a) (k : 2*y≤d) : d-a≥a ∧ (d-a=a ↔ d=2*y) := by
  unfold visits at *
  grind

end Talmud.DailyProvision

import VerifiedTalmud.Catalog

namespace Talmud.PriestAdmission
open Catalog
set_option autoImplicit false

def clear (p : Person) (a b : Nat) := p=«shimon-bar-yochai» ∧ a+b=15

theorem shortfall (a b : Nat) (h : a+b≤15) : ¬clear «shimon-bar-yochai» a b ↔ a+b<15 := by
  unfold clear at *
  grind

theorem balance (a b c d : Nat) (h : clear «shimon-bar-yochai» a b) (k : clear «shimon-bar-yochai» c d) : (a<c ↔ d<b) ∧ (a=c ↔ d=b) := by
  unfold clear at *
  grind

end Talmud.PriestAdmission

import VerifiedTalmud.Catalog

namespace Talmud.HighCourtCount
open Catalog
set_option autoImplicit false

def bulls (p : Person) (t b : Nat) := p=«shimon-bar-yochai» ∧ (b=t+1 ∧ 0<t)

theorem inference (t : Nat) : (bulls «shimon-bar-yochai» t 2 ↔ t=1) ∧ ¬bulls «shimon-bar-yochai» t 1 := by
  unfold bulls at *
  grind

theorem difference (t b : Nat) (x : bulls «shimon-bar-yochai» t b) : (b=8 ↔ t=7) ∧ (b-2=t-1) := by
  unfold bulls at *
  grind

end Talmud.HighCourtCount

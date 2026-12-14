import VerifiedTalmud.Catalog

namespace Talmud.NisanPriorDay
open Catalog
set_option autoImplicit false

def covered (p : Person) (s d : Nat) := p=«rav» ∧ (d=1 ∨ (s≤d+1 ∧ d≤8))

theorem difference (d : Nat) : (covered «rav» 1 d ∧ ¬(covered «rav» 2 d)) ↔ d=0 := by
  unfold covered at *
  grind

theorem same_month (d : Nat) (h : 1≤d) : (covered «rav» 1 d ↔ covered «rav» 2 d) ∧ (covered «rav» 2 d ↔ d≤8) := by
  unfold covered at *
  grind

end Talmud.NisanPriorDay

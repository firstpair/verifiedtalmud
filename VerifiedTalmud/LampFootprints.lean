import VerifiedTalmud.Catalog

namespace Talmud.LampFootprints
open Catalog
set_option autoImplicit false

def fit (p : Person) (n w : Nat) := p=«bar-kappara» ∧ n*(33+33+33)≤w

theorem courtyard (n : Nat) : (fit «bar-kappara» n 135 ↔ n≤1) ∧ (fit «bar-kappara» n 187 ↔ n≤1) := by
  unfold fit at *
  grind

theorem overlap (w : Nat) (h : fit «bar-kappara» 2 (187+w)) : 11≤w ∧ fit «bar-kappara» 2 (187+11) := by
  unfold fit at *
  grind

end Talmud.LampFootprints

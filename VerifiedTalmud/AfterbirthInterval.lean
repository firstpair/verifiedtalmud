import VerifiedTalmud.Catalog

namespace Talmud.AfterbirthInterval
open Catalog
set_option autoImplicit false

def ascribe (p : Person) (v : Prop) (d : Nat) := p=«rav» ∧ (1≤d ∧ ((v ∧ d≤10) ∨ d≤3))

theorem different (d : Nat) : (ascribe «rav» True d ∧ ¬ ascribe «rav» False d) ↔ 4≤d ∧ d≤10 := by
  unfold ascribe at *
  grind

theorem lastDay (v : Prop) (d : Nat) (x : ascribe «rav» v d) : ¬ ascribe «rav» v (d+1) ↔ (v ∧ d=10) ∨ (¬v ∧ d=3) := by
  unfold ascribe at *
  grind

end Talmud.AfterbirthInterval

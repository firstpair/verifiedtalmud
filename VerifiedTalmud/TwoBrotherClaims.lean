import VerifiedTalmud.Catalog

namespace Talmud.TwoBrotherClaims
open Catalog
set_option autoImplicit false

def widow (p : Person) (b d : Nat) := p=«rabbi-chiyya» ∧ (b=3 ∧ d≤b ∧ d>0)

theorem survivor (b d : Nat) (x : widow «rabbi-chiyya» b d) : (b-d=1 ↔ d=2) ∧ (d=1 → b-d=2) := by
  unfold widow at *
  grind

theorem bar (b d : Nat) (x : widow «rabbi-chiyya» b d) (q : b-d=1) : d>b-d ∧ d≠1 := by
  unfold widow at *
  grind

end Talmud.TwoBrotherClaims

import VerifiedTalmud.Catalog

namespace Talmud.RestPlacement
open Catalog
set_option autoImplicit false

def placed (p : Person) (d : Nat) (r : Prop) := p=«abaye» ∧ (4≤d ↔ r)

theorem inside (d : Nat) (r : Prop) (h : d<4) : (placed «abaye» d r ∧ ¬placed «abaye» (d+4) r) ↔ ¬r := by
  unfold placed at *
  grind

theorem flip (d e : Nat) (r : Prop) (x : placed «abaye» d r) (y : ¬placed «abaye» e r) : (d<4 ↔ 4≤e) ∧ (e<4 ↔ 4≤d) := by
  unfold placed at *
  grind

end Talmud.RestPlacement

import VerifiedTalmud.Catalog

namespace Talmud.PegHeight
open Catalog
set_option autoImplicit false

def peg (p : Person) (h : Nat) (a b : Prop) := p=«abaye» ∧ (h>0 ∧ a ∧ (b ↔ 3≤h))

theorem gap (h : Nat) (a b : Prop) (x : peg «abaye» h a b) : (a ∧ ¬b ↔ h=1 ∨ h=2) := by
  unfold peg at *
  grind

theorem growth (h k : Nat) (a b : Prop) (x : peg «abaye» h a b) (y : ¬b) : (peg «abaye» (h+k) a True ↔ k≥3-h) := by
  unfold peg at *
  grind

end Talmud.PegHeight

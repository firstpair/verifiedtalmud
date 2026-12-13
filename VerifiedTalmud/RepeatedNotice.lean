import VerifiedTalmud.Catalog

namespace Talmud.RepeatedNotice
open Catalog
set_option autoImplicit false

def eligible (p : Person) (i : Prop) (d : Nat) := p=«abaye» ∧ (¬i ∨ 30≤d)

theorem delay (i : Prop) (d : Nat) (k : d<30) : ¬eligible «abaye» i d ↔ i := by
  unfold eligible at *
  grind

theorem lastDay (i : Prop) (d : Nat) (k : ¬eligible «abaye» i d) (h : eligible «abaye» i (d+1)) : d=29 ∧ i := by
  unfold eligible at *
  grind

end Talmud.RepeatedNotice

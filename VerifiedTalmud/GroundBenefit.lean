import VerifiedTalmud.Catalog

namespace Talmud.GroundBenefit
open Catalog
set_option autoImplicit false

def threshold (p : Person) (i b : Prop) (n t : Nat) := p=«abaye» ∧ ((i ∨ b) ∧ 0<n ∨ t≤n)

theorem other (n t : Nat) (h : 0<n) (x : ¬threshold «abaye» False False n t) : n<t ∧ threshold «abaye» False True n t := by
  unfold threshold at *
  grind

theorem quantity (i b : Prop) (n t : Nat) : (threshold «abaye» i b n t ∧ ¬threshold «abaye» False False n t) ↔ 0<n ∧ n<t ∧ (i ∨ b) := by
  unfold threshold at *
  grind

end Talmud.GroundBenefit

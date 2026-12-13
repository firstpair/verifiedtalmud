import VerifiedTalmud.Catalog

namespace Talmud.MarriageRations
open Catalog
set_option autoImplicit false

def dispute (p : Person) (d e : Prop) (s t : Nat) := p=«abaye» ∧ d ∧ e ∧ t=2*s

theorem shortfall (d e : Prop) (s t : Nat) (h : dispute «abaye» d e s t) : t-s=s ∧ (s<t ↔ 0<t) := by
  unfold dispute at *
  grind

theorem either (d e : Prop) (s : Nat) : ¬dispute «abaye» d e s (2*s) ↔ ¬d ∨ ¬e := by
  unfold dispute at *
  grind

end Talmud.MarriageRations

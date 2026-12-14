import VerifiedTalmud.Catalog

namespace Talmud.StandingInBreach
open Catalog
set_option autoImplicit false

def contrast (p : Person) (v d r : Prop) := p=«moses» ∧ (v ∧ (v → d) ∧ (d → r))

theorem counter (v d r : Prop) (x : contrast «moses» v d r) : ¬(d → ¬r) ∧ r := by
  unfold contrast at *
  grind

theorem insufficient (d : Prop) : (contrast «moses» True d True ↔ d) ∧ ¬contrast «moses» False d True := by
  unfold contrast at *
  grind

end Talmud.StandingInBreach

import VerifiedTalmud.Catalog

namespace Talmud.ExpertCompensation
open Catalog
set_option autoImplicit false

def liable (p : Person) (l e : Prop) := p=«rabbi-akiva» ∧ (l ∧ ¬e)

theorem exemption (l e : Prop) : (l ∧ ¬liable «rabbi-akiva» l e) ↔ l ∧ e := by
  unfold liable at *
  grind

theorem reversal (e : Prop) : (liable «rabbi-akiva» True e ↔ liable «rabbi-akiva» False e) ↔ e := by
  unfold liable at *
  grind

end Talmud.ExpertCompensation

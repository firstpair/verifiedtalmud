import VerifiedTalmud.Catalog

namespace Talmud.PrecociousStudy
open Catalog
set_option autoImplicit false

def caseOf (p : Person) (e d : Prop) := p=«rabbi-simon» ∧ (e ∧ d)

theorem contrast (e d b : Prop) : (caseOf «rabbi-simon» e d ∧ ¬b) ↔ e ∧ d ∧ ¬b := by
  unfold caseOf at *
  grind

theorem independent (e d b : Prop) (x : b) : ¬caseOf «rabbi-simon» e d ↔ (¬e ∨ ¬d) ∧ b := by
  unfold caseOf at *
  grind

end Talmud.PrecociousStudy

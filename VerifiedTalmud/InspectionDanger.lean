import VerifiedTalmud.Catalog

namespace Talmud.InspectionDanger
open Catalog
set_option autoImplicit false

def peril (p : Person) (m d h : Prop) := p=«rabbi-elazar-b-pedat» ∧ ((m ∧ ¬d → ¬h))

theorem objection (m d h : Prop) (x : peril «rabbi-elazar-b-pedat» m d h) (q : m ∧ h) : d ∧ ¬(m → ¬h) := by
  unfold peril at *
  grind

theorem scope (m d : Prop) : (peril «rabbi-elazar-b-pedat» m d True ∧ peril «rabbi-elazar-b-pedat» m d False) ↔ ¬m ∨ d := by
  unfold peril at *
  grind

end Talmud.InspectionDanger

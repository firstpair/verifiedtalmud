import VerifiedTalmud.Catalog

namespace Talmud.LimitedConcurrence
open Catalog
set_option autoImplicit false

def agreement (p : Person) (m a d : Prop) := p=«rabbi-yochanan-b-napacha» ∧ (m ∧ ¬a ∧ (d → ¬m))

theorem restrict (m a d : Prop) (h : agreement «rabbi-yochanan-b-napacha» m a d) : ¬d ∧ ¬(m → a) := by
  unfold agreement at *
  grind

theorem converse : ¬agreement «rabbi-yochanan-b-napacha» False False False ∧ agreement «rabbi-yochanan-b-napacha» True False False := by
  unfold agreement at *
  grind

end Talmud.LimitedConcurrence

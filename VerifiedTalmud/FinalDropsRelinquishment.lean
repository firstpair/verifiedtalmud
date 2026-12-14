import VerifiedTalmud.Catalog

namespace Talmud.FinalDropsRelinquishment
open Catalog
set_option autoImplicit false

def seller (p : Person) (t d : Prop) := p=«rabbi-abahu» ∧ (¬t ∧ d)

theorem distinct (d : Prop) : (seller «rabbi-abahu» False d ∧ ¬seller «rabbi-abahu» True d) ↔ d := by
  unfold seller at *
  grind

theorem inference (t d : Prop) (x : ¬seller «rabbi-abahu» t d) : (d → t) ∧ (¬t → ¬d) := by
  unfold seller at *
  grind

end Talmud.FinalDropsRelinquishment

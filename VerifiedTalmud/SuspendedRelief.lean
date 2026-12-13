import VerifiedTalmud.Catalog

namespace Talmud.SuspendedRelief
open Catalog
set_option autoImplicit false

def protect (p : Person) (d s : Prop) := p=«rava» ∧ (¬d ∨ s)

theorem redundant (d s : Prop) (x : protect «rava» d s) (h : d) : s ∧ ¬protect «rava» True False := by
  unfold protect at *
  grind

theorem alternatives (d : Prop) : protect «rava» d True ∧ protect «rava» d False ↔ ¬d := by
  unfold protect at *
  grind

end Talmud.SuspendedRelief

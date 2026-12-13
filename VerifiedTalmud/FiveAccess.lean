import VerifiedTalmud.Catalog

namespace Talmud.FiveAccess
open Catalog
set_option autoImplicit false

def passage (p : Person) (r e c : Prop) := p=«rabbi-akiva» ∧ ((r → ¬c) ∧ (c → e))

theorem obstacle (r e c : Prop) (h : passage «rabbi-akiva» r e c) : (c → e ∧ ¬r) ∧ (r ∨ ¬e → ¬c) := by
  unfold passage at *
  grind

theorem limits (r e : Prop) : (passage «rabbi-akiva» r e True ↔ ¬r ∧ e) ∧ passage «rabbi-akiva» r e False := by
  unfold passage at *
  grind

end Talmud.FiveAccess

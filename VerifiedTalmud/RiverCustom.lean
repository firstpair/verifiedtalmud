import VerifiedTalmud.Catalog

namespace Talmud.RiverCustom
open Catalog
set_option autoImplicit false

def obligation (p : Person) (r d : Prop) := p=«rav-ashi» ∧ (d ∨ r)

theorem returning (d : Prop) : (obligation «rav-ashi» True d ∧ ¬obligation «rav-ashi» False d) ↔ ¬d := by
  unfold obligation at *
  grind

theorem departure (r d : Prop) (h : ¬obligation «rav-ashi» r d) : ¬r ∧ ¬d ∧ obligation «rav-ashi» True d := by
  unfold obligation at *
  grind

end Talmud.RiverCustom

import VerifiedTalmud.Catalog

namespace Talmud.CompliancePraise
open Catalog
set_option autoImplicit false

def praise (p : Person) (c r : Prop) := p=«rabbi-ila-jerusalem» ∧ (c → r)

theorem conflict (c r : Prop) (x : praise «rabbi-ila-jerusalem» c r) (h : c) (m : Prop) (y : m → ¬r) : r ∧ ¬m := by
  unfold praise at *
  grind

theorem limits (c r : Prop) (x : praise «rabbi-ila-jerusalem» c r) : (¬r → ¬c) ∧ praise «rabbi-ila-jerusalem» False r ∧ praise «rabbi-ila-jerusalem» False (¬r) := by
  unfold praise at *
  grind

end Talmud.CompliancePraise

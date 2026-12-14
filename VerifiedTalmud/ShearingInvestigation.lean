import VerifiedTalmud.Catalog

namespace Talmud.ShearingInvestigation
open Catalog
set_option autoImplicit false

def objection (p : Person) (i r t : Prop) := p=«rav-sheshet» ∧ ((i → r) ∧ (r → ¬t))

theorem conflict (i r t : Prop) (h : objection «rav-sheshet» i r t) (k : t) : ¬i ∧ ¬r := by
  unfold objection at *
  grind

theorem agreement (i r t : Prop) (h : objection «rav-sheshet» i r t) (k : i) : r ∧ ¬t := by
  unfold objection at *
  grind

end Talmud.ShearingInvestigation

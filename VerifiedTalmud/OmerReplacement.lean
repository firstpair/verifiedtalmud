import VerifiedTalmud.Catalog

namespace Talmud.OmerReplacement
open Catalog
set_option autoImplicit false

def concession (p : Person) (e r : Prop) := p=«rav-nachman-b-yaakov» ∧ e ∧ r

theorem gap (e r : Prop) : r ∧ ¬concession «rav-nachman-b-yaakov» e r ↔ r ∧ ¬e := by
  unfold concession at *
  grind

theorem separate (r : Prop) : concession «rav-nachman-b-yaakov» True r ∧ ¬concession «rav-nachman-b-yaakov» False r ↔ r := by
  unfold concession at *
  grind

end Talmud.OmerReplacement

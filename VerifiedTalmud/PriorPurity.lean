import VerifiedTalmud.Catalog

namespace Talmud.PriorPurity
open Catalog
set_option autoImplicit false

def necessary (p : Person) (l t : Prop) := p=«rav-sheshet» ∧ l → t

theorem exclude (l t : Prop) (x : necessary «rav-sheshet» l t) (a : ¬t) : ¬l ∧ ¬necessary «rav-sheshet» True t := by
  unfold necessary at *
  grind

theorem converse (t : Prop) : necessary «rav-sheshet» True t ∧ necessary «rav-sheshet» False t ↔ t := by
  unfold necessary at *
  grind

end Talmud.PriorPurity

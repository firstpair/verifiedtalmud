import VerifiedTalmud.Catalog

namespace Talmud.TentativeFormula
open Catalog
set_option autoImplicit false

def extension (p : Person) (e t : Prop) := p=«rabbi-akiva» ∧ (e ∨ t)

theorem difference (e t : Prop) : extension «rabbi-akiva» e t ∧ ¬e ↔ t ∧ ¬e := by
  unfold extension at *
  grind

theorem uncertain (e : Prop) : (extension «rabbi-akiva» e True ↔ extension «rabbi-akiva» e False) ↔ e := by
  unfold extension at *
  grind

end Talmud.TentativeFormula

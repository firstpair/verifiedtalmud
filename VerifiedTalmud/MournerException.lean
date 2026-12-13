import VerifiedTalmud.Catalog

namespace Talmud.MournerException
open Catalog
set_option autoImplicit false

def applies (p : Person) (t e : Prop) := p=«rav» ∧ (¬t ∨ e)

theorem exception (t : Prop) : (applies «rav» t True ∧ ¬ applies «rav» t False) ↔ t := by
  unfold applies at *
  grind

theorem regular (t e : Prop) (x : ¬ applies «rav» t e) : t ∧ ¬e ∧ applies «rav» (¬t) e := by
  unfold applies at *
  grind

end Talmud.MournerException

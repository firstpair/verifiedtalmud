import VerifiedTalmud.Catalog

namespace Talmud.JoyTrembling
open Catalog
set_option autoImplicit false

def trembling (p : Person) (j t : Prop) := p=«rav» ∧ ((j → t))

theorem combined (j t : Prop) (x : trembling «rav» j t) (q : j ∨ ¬t) : (j ↔ t) ∧ ¬(j ∧ ¬t) := by
  unfold trembling at *
  grind

theorem converse (t : Prop) : (trembling «rav» True t ∧ trembling «rav» False t) ↔ t := by
  unfold trembling at *
  grind

end Talmud.JoyTrembling

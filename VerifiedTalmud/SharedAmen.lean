import VerifiedTalmud.Catalog

namespace Talmud.SharedAmen
open Catalog
set_option autoImplicit false

def reply (p : Person) (e w : Prop) := p=«rabbi-oshaya» ∧ (¬w ∨ e)

theorem distinction (e : Prop) : (reply «rabbi-oshaya» e False ∧ ¬reply «rabbi-oshaya» e True) ↔ ¬e := by
  unfold reply at *
  grind

theorem evidence (w : Prop) : (reply «rabbi-oshaya» True w ∧ reply «rabbi-oshaya» False w) ↔ ¬w := by
  unfold reply at *
  grind

end Talmud.SharedAmen

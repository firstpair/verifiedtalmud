import VerifiedTalmud.Catalog

namespace Talmud.KetubahChange
open Catalog
set_option autoImplicit false

def collect (p : Person) (r w d : Prop) := p=«rav» ∧ (r ∨ ¬w ∨ d)

theorem revision (w d : Prop) : (collect «rav» True w d ∧ ¬collect «rav» False w d) ↔ w ∧ ¬d := by
  unfold collect at *
  grind

theorem stability (w d : Prop) : (collect «rav» True w d ↔ collect «rav» False w d) ↔ ¬w ∨ d := by
  unfold collect at *
  grind

end Talmud.KetubahChange

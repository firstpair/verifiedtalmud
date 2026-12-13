import VerifiedTalmud.Catalog

namespace Talmud.SoilBlessing
open Catalog
set_option autoImplicit false

def warrant (p : Person) (u g : Prop) := p=«rabbi-yehudah-b-ilai» ∧ (u ∨ g)

theorem independent (u g : Prop) (x : warrant «rabbi-yehudah-b-ilai» u g) (a : ¬u) : g ∧ warrant «rabbi-yehudah-b-ilai» False g := by
  unfold warrant at *
  grind

theorem attribution (u g : Prop) : (warrant «rabbi-yehudah-b-ilai» u g ∧ ¬warrant «rabbi-yehudah-b-ilai» False g) ↔ u ∧ ¬g := by
  unfold warrant at *
  grind

end Talmud.SoilBlessing

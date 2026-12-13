import VerifiedTalmud.Catalog

namespace Talmud.RopeDistinction
open Catalog
set_option autoImplicit false

def rope (p : Person) (v w c : Prop) := p=«rabbi-yehudah-b-ilai» ∧ (w ∧ (v ∨ ¬c))

theorem dispute (w c : Prop) : (rope «rabbi-yehudah-b-ilai» True w c ∧ ¬ rope «rabbi-yehudah-b-ilai» False w c) ↔ w ∧ c := by
  unfold rope at *
  grind

theorem permanent (v c : Prop) : ¬ rope «rabbi-yehudah-b-ilai» v False c ∧ rope «rabbi-yehudah-b-ilai» v True False := by
  unfold rope at *
  grind

end Talmud.RopeDistinction

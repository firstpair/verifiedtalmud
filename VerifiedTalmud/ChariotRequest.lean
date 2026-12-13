import VerifiedTalmud.Catalog

namespace Talmud.ChariotRequest
open Catalog
set_option autoImplicit false

def restriction (p : Person) (t w i : Prop) := p=«rabban-yochanan-b-zakkai» ∧ (t ∧ ¬(w ∧ i))

theorem exception (w i : Prop) : ¬ restriction «rabban-yochanan-b-zakkai» True w i ↔ w ∧ i := by
  unfold restriction at *
  grind

theorem reverse (w i : Prop) : (restriction «rabban-yochanan-b-zakkai» True w i ∧ ¬ restriction «rabban-yochanan-b-zakkai» False w i) ↔ ¬w ∨ ¬i := by
  unfold restriction at *
  grind

end Talmud.ChariotRequest

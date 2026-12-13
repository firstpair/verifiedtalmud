import VerifiedTalmud.Catalog

namespace Talmud.StopperBand
open Catalog
set_option autoImplicit false

def grounds (p : Person) (i w : Prop) := p=«rabbi-yehudah-b-bava» ∧ ¬i ∧ ¬w

theorem weaken (i w : Prop) (h : grounds «rabbi-yehudah-b-bava» i w) : ¬i ∧ ¬w ∧ ¬grounds «rabbi-yehudah-b-bava» True w ∧ ¬grounds «rabbi-yehudah-b-bava» i True := by
  unfold grounds at *
  grind

theorem both (i w : Prop) : ¬grounds «rabbi-yehudah-b-bava» i w ∧ ¬grounds «rabbi-yehudah-b-bava» (¬i) (¬w) ↔ ¬(i ↔ w) := by
  unfold grounds at *
  grind

end Talmud.StopperBand

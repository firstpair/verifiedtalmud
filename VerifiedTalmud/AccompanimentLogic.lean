import VerifiedTalmud.Catalog

namespace Talmud.AccompanimentLogic
open Catalog
set_option autoImplicit false

def escort (p : Person) (a h r : Prop) := p=«rabbi-meir» ∧ ((a → ¬h) ∧ (r → h))

theorem consequence (a h r : Prop) (x : escort «rabbi-meir» a h r) (y : a) : ¬r := by
  unfold escort at *
  grind

theorem reconstruct (a h r : Prop) (x : escort «rabbi-meir» a h r) (y : r) : h ∧ ¬a := by
  unfold escort at *
  grind

end Talmud.AccompanimentLogic

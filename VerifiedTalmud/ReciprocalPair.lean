import VerifiedTalmud.Catalog

namespace Talmud.ReciprocalPair
open Catalog
set_option autoImplicit false

def allowed (i j : Prop) := (¬(i ↔ j))

theorem matching (i j : Prop) : allowed i j ↔ allowed (¬i) (¬j) := by
  unfold allowed at *
  grind

theorem forced (i j : Prop) (x : allowed i j) : ¬allowed i (¬j) ∧ ¬allowed (¬i) j := by
  unfold allowed at *
  grind

end Talmud.ReciprocalPair

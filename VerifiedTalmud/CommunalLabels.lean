import VerifiedTalmud.Catalog

namespace Talmud.CommunalLabels
open Catalog
set_option autoImplicit false

def vow (c i : Prop) := (c ↔ i)

theorem invert (c i : Prop) : (vow c i ↔ vow (¬c) (¬i)) ∧ ¬(vow c i ↔ vow (¬c) i) := by
  unfold vow at *
  grind

theorem physical (c i b : Prop) (x : ¬(i ↔ b)) : (vow c i ↔ ¬ vow c b) := by
  unfold vow at *
  grind

end Talmud.CommunalLabels

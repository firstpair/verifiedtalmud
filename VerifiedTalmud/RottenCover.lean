import VerifiedTalmud.Catalog

namespace Talmud.RottenCover
open Catalog
set_option autoImplicit false

def cases (c d r : Prop) := ((c → ¬d) ∧ (¬c → d) ∧ ¬r)

theorem opposite (c d r : Prop) (x : cases c d r) : (d ↔ ¬c) ∧ ¬(d ∧ r) := by
  unfold cases at *
  grind

theorem notSettled (c d : Prop) (x : cases c d False) : ¬cases c d True ∧ cases (¬c) (¬d) False := by
  unfold cases at *
  grind

end Talmud.RottenCover

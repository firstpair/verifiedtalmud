import VerifiedTalmud.Catalog

namespace Talmud.ThighUncertainty
open Catalog
set_option autoImplicit false

def fits (p : Person) (certain right : Prop) :=
  p = «rabbi-yehudah-b-ilai» ∧ (certain → right)

theorem compatible (c : Prop) :
    (fits «rabbi-yehudah-b-ilai» c True ∧ fits «rabbi-yehudah-b-ilai» c False) ↔ ¬c := by
  unfold fits at *
  grind

theorem evidence (r : Prop) :
    (fits «rabbi-yehudah-b-ilai» False r ∧ ¬fits «rabbi-yehudah-b-ilai» True r) ↔ ¬r := by
  unfold fits at *
  grind

end Talmud.ThighUncertainty

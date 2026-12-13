import VerifiedTalmud.Catalog

namespace Talmud.MarriageScope
open Catalog
set_option autoImplicit false

def barred (p : Person) (pressure divorce marital : Prop) :=
  p = «rabbi-yehudah-b-ilai» ∧ (pressure ∨ divorce) ∧ marital

theorem contexts (a b : Prop) :
    (barred «rabbi-yehudah-b-ilai» True False a ↔ barred «rabbi-yehudah-b-ilai» False True b) ↔ (a ↔ b) := by
  unfold barred at *
  grind

theorem literal (x y m : Prop) :
    ((x ∨ y) ∧ ¬barred «rabbi-yehudah-b-ilai» x y m) ↔ (x ∨ y) ∧ ¬m := by
  unfold barred at *
  grind

end Talmud.MarriageScope

import VerifiedTalmud.Catalog

namespace Talmud.RestoredHazard
open Catalog
set_option autoImplicit false

def restored (p : Person) (r i l : Prop) := p=«rabbi-elazar-b-pedat» ∧ ((r → (l ↔ i)))

theorem diagnosis (r i l : Prop) (x : restored «rabbi-elazar-b-pedat» r i l) (h : ¬(i ↔ l)) : ¬r ∧ (i ↔ ¬l) := by
  unfold restored at *
  grind

theorem abandonment (r : Prop) : (restored «rabbi-elazar-b-pedat» r False False ∧ restored «rabbi-elazar-b-pedat» r False True) ↔ ¬r := by
  unfold restored at *
  grind

end Talmud.RestoredHazard

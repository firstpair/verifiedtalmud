import VerifiedTalmud.Catalog

namespace Talmud.MatchedHalves
open Catalog
set_option autoImplicit false

def reading (p : Person) (a b l : Prop) := p=«rabbi-yehudah-b-ilai» ∧ (a ∧ b ∨ ¬a ∧ ¬b ∧ l)

theorem mixed (a b l : Prop) (x : ¬(a ↔ b)) : ¬reading «rabbi-yehudah-b-ilai» a b l ∧ ¬reading «rabbi-yehudah-b-ilai» a b (¬l) := by
  unfold reading at *
  grind

theorem distinguish (a b l : Prop) : ¬(reading «rabbi-yehudah-b-ilai» a b l ↔ reading «rabbi-yehudah-b-ilai» a b (¬l)) ↔ ¬a ∧ ¬b := by
  unfold reading at *
  grind

end Talmud.MatchedHalves

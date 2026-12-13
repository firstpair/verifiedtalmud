import VerifiedTalmud.Catalog

namespace Talmud.PublicPlanting
open Catalog
set_option autoImplicit false

def liability (p : Person) (f c : Prop) := p=«rabbi-yehudah-b-ilai» ∧ (¬f ∧ ¬c)

theorem gap (f c : Prop) : (¬f ∧ ¬liability «rabbi-yehudah-b-ilai» f c) ↔ ¬f ∧ c := by
  unfold liability at *
  grind

theorem inference (f c : Prop) (h : ¬liability «rabbi-yehudah-b-ilai» f c) : (¬f → c) ∧ (¬c → f) ∧ (liability «rabbi-yehudah-b-ilai» f False ↔ ¬f) := by
  unfold liability at *
  grind

end Talmud.PublicPlanting

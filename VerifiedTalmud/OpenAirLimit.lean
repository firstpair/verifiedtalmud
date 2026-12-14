import VerifiedTalmud.Catalog

namespace Talmud.OpenAirLimit
open Catalog
set_option autoImplicit false

def passes (p : Person) (a : Nat) (v w : Prop) := p=«rav-huna-b-r-yehoshua» ∧ (v ∧ (¬w ∨ a≤5000))

theorem inference (a : Nat) (v w : Prop) (x : v) (y : ¬passes «rav-huna-b-r-yehoshua» a v w) : w ∧ 5000<a := by
  unfold passes at *
  grind

theorem change (a d : Nat) : (passes «rav-huna-b-r-yehoshua» a True True ∧ ¬passes «rav-huna-b-r-yehoshua» (a+d) True True) ↔ a≤5000 ∧ 5000-a<d := by
  unfold passes at *
  grind

end Talmud.OpenAirLimit

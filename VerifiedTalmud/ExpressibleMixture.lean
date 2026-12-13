import VerifiedTalmud.Catalog

namespace Talmud.ExpressibleMixture
open Catalog
set_option autoImplicit false

def forbidden (p : Person) (n w : Prop) := p=«rabbi-yehudah-b-ilai» ∧ (n ∧ ¬w)

theorem alternative (n w : Prop) (x : forbidden «rabbi-yehudah-b-ilai» n w) : ¬forbidden «rabbi-yehudah-b-ilai» (¬n) w ∧ ¬forbidden «rabbi-yehudah-b-ilai» n (¬w) := by
  unfold forbidden at *
  grind

theorem ambiguity (n w : Prop) (h : ¬forbidden «rabbi-yehudah-b-ilai» n w) : (n → w) ∧ (¬w → ¬n) := by
  unfold forbidden at *
  grind

end Talmud.ExpressibleMixture

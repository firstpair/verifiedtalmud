import VerifiedTalmud.Catalog

namespace Talmud.PersianAnalogy
open Catalog
set_option autoImplicit false

def analogy (p : Person) (f b r : Prop) := p=«rabbi-yehudah-b-ilai» ∧ ((f ∧ b → r))

theorem argument (f b r : Prop) (h : analogy «rabbi-yehudah-b-ilai» f b r) (x : f) : (b → r) ∧ (¬r → ¬b) := by
  unfold analogy at *
  grind

theorem limits (f b : Prop) : (analogy «rabbi-yehudah-b-ilai» f b True ∧ analogy «rabbi-yehudah-b-ilai» f b False) ↔ ¬f ∨ ¬b := by
  unfold analogy at *
  grind

end Talmud.PersianAnalogy

import VerifiedTalmud.Catalog

namespace Talmud.HarpVolume
open Catalog
set_option autoImplicit false

def analogy (p : Person) (s l n : Prop) := p=«rabbi-yehudah-b-ilai» ∧ ((s → l) ∧ (l → n))

theorem name (s l n : Prop) (x : analogy «rabbi-yehudah-b-ilai» s l n) (h : s) : n ∧ l := by
  unfold analogy at *
  grind

theorem converse (s : Prop) : (analogy «rabbi-yehudah-b-ilai» s True True ∧ analogy «rabbi-yehudah-b-ilai» s False True) ↔ ¬s := by
  unfold analogy at *
  grind

end Talmud.HarpVolume

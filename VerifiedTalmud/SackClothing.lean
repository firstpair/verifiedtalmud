import VerifiedTalmud.Catalog

namespace Talmud.SackClothing
open Catalog
set_option autoImplicit false

def analogy (p : Person) (c s : Prop) := p=«rav-yosef-b-chiyya» ∧ (c ∧ ¬s)

theorem limit (c s : Prop) (h : analogy «rav-yosef-b-chiyya» c s) : ¬(c → s) ∧ ¬analogy «rav-yosef-b-chiyya» c True := by
  unfold analogy at *
  grind

theorem contrast (c s : Prop) (x : analogy «rav-yosef-b-chiyya» c s) (d : Prop) (y : ¬analogy «rav-yosef-b-chiyya» c d) : ¬s ∧ d := by
  unfold analogy at *
  grind

end Talmud.SackClothing

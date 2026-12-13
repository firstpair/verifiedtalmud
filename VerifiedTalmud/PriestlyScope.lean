import VerifiedTalmud.Catalog

namespace Talmud.PriestlyScope
open Catalog
set_option autoImplicit false

def analogy (p : Person) (t c : Prop) := p=«rav-zera» ∧ ((t → c))

theorem test (t c : Prop) (x : analogy «rav-zera» t c) : (¬c → ¬t) ∧ ¬analogy «rav-zera» True False := by
  unfold analogy at *
  grind

theorem converse (c : Prop) : (analogy «rav-zera» True c ∧ analogy «rav-zera» False c) ↔ c := by
  unfold analogy at *
  grind

end Talmud.PriestlyScope

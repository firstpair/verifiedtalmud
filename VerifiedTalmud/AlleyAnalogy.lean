import VerifiedTalmud.Catalog

namespace Talmud.AlleyAnalogy
open Catalog
set_option autoImplicit false

def analogy (p : Person) (w r a : Prop) := p=«rav-zera» ∧ ((a → w ∧ r))

theorem failure (w r a : Prop) (x : analogy «rav-zera» w r a) (q : ¬w ∨ ¬r) : ¬a := by
  unfold analogy at *
  grind

theorem repair (w r : Prop) : (analogy «rav-zera» True r True ∧ analogy «rav-zera» w True True) ↔ w ∧ r := by
  unfold analogy at *
  grind

end Talmud.AlleyAnalogy

import VerifiedTalmud.Catalog

namespace Talmud.NazirIntervals
open Catalog
set_option autoImplicit false

def reading (p : Person) (f n y : Prop) := p=«rav-zera» ∧ (¬(f ∧ n) ∧ (f → ¬y) ∧ (n → y))

theorem disagreement (f n a b : Prop) (x : reading «rav-zera» f n a) (k : reading «rav-zera» f n b) (h : ¬(a ↔ b)) : ¬f ∧ ¬n := by
  unfold reading at *
  grind

theorem ambiguous (f n : Prop) : (reading «rav-zera» f n True ∧ reading «rav-zera» f n False) ↔ ¬f ∧ ¬n := by
  unfold reading at *
  grind

end Talmud.NazirIntervals

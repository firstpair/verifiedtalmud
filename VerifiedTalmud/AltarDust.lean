import VerifiedTalmud.Catalog

namespace Talmud.AltarDust
open Catalog
set_option autoImplicit false

def feasible (p : Person) (a n i c : Prop) := p=«rav-zera» ∧ a ∧ ((n ∧ ¬i) ∨ (¬n ∧ ¬c))

theorem blocked (a n : Prop) : ¬feasible «rav-zera» a n True True := by
  unfold feasible at *
  grind

theorem upper (a i c : Prop) (x : a) : (¬feasible «rav-zera» a True i c ∧ ¬feasible «rav-zera» a False i c) ↔ i ∧ c := by
  unfold feasible at *
  grind

end Talmud.AltarDust

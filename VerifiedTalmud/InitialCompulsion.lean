import VerifiedTalmud.Catalog

namespace Talmud.InitialCompulsion
open Catalog
set_option autoImplicit false

def exceptional (p : Person) (i f n : Prop) := p=«rava» ∧ (f ∨ i ∧ n)

theorem opening (f n : Prop) : (exceptional «rava» True f n ∧ ¬ exceptional «rava» False f n) ↔ ¬f ∧ n := by
  unfold exceptional at *
  grind

theorem contrast (i f n : Prop) (x : exceptional «rava» i f n) (h : ¬f) : i ∧ n ∧ ¬ exceptional «rava» i f False := by
  unfold exceptional at *
  grind

end Talmud.InitialCompulsion

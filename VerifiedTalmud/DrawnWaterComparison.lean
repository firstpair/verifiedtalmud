import VerifiedTalmud.Catalog

namespace Talmud.DrawnWaterComparison
open Catalog
set_option autoImplicit false

def allDrawn (p : Person) (t d : Nat) := p=«rabbi-yochanan-b-napacha» ∧ (0<t ∧ d=t)

theorem conflict (t d : Nat) (x : allDrawn «rabbi-yochanan-b-napacha» t d) : ¬(d<t-d) ∧ d>t-d := by
  unfold allDrawn at *
  grind

theorem dilution (t d f : Nat) (h : allDrawn «rabbi-yochanan-b-napacha» t d) : d<t+f-d ↔ t<f := by
  unfold allDrawn at *
  grind

end Talmud.DrawnWaterComparison

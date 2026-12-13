import VerifiedTalmud.Catalog

namespace Talmud.SevenDaysAnalogy
open Catalog
set_option autoImplicit false

def allocation (p : Person) (d f s : Prop) := p=«rabbi-eliezer-b-hyrcanus» ∧ ((f → ¬d) ∧ (d ∨ s))

theorem alternate (d f s : Prop) (h : allocation «rabbi-eliezer-b-hyrcanus» d f s) (x : f) : s ∧ ¬d := by
  unfold allocation at *
  grind

theorem pressure (d f : Prop) : allocation «rabbi-eliezer-b-hyrcanus» d f False ↔ d ∧ ¬f := by
  unfold allocation at *
  grind

end Talmud.SevenDaysAnalogy

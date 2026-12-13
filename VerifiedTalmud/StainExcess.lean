import VerifiedTalmud.Catalog

namespace Talmud.StainExcess
open Catalog
set_option autoImplicit false

def allowed (p : Person) (g u e : Nat) := p=«rabbi-yannai» ∧ g-e≤u

theorem residual (g u e : Nat) (h : u<g) : allowed «rabbi-yannai» g u e ↔ g-u≤e := by
  unfold allowed at *
  grind

theorem minimal (g u e : Nat) (h : u<g) (k : e≤g) : (allowed «rabbi-yannai» g u e ∧ ¬allowed «rabbi-yannai» g u (e-1)) ↔ g-e=u := by
  unfold allowed at *
  grind

end Talmud.StainExcess

import VerifiedTalmud.Catalog

namespace Talmud.OilClauses
open Catalog
set_option autoImplicit false

def coexist (p : Person) (e f r : Prop) := p=«rav-zera» ∧ ((e ∧ f → r))

theorem split (e f r : Prop) (x : coexist «rav-zera» e f r) (h : e ∧ f) : r ∧ ¬(e → ¬f) := by
  unfold coexist at *
  grind

theorem literary (e r : Prop) (h : ¬r) : coexist «rav-zera» e True r ↔ ¬e := by
  unfold coexist at *
  grind

end Talmud.OilClauses

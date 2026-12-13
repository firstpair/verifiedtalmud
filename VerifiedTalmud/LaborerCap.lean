import VerifiedTalmud.Catalog

namespace Talmud.LaborerCap
open Catalog
set_option autoImplicit false

def allowed (p : Person) (w e : Nat) := p=«rabbi-elazar-hisma» ∧ (e≤w)

theorem remaining (w e : Nat) (h : allowed «rabbi-elazar-hisma» w e) (a : Nat) : allowed «rabbi-elazar-hisma» w (e+a) ↔ a≤w-e := by
  unfold allowed at *
  grind

theorem aggregation (w e f : Nat) (h : ¬allowed «rabbi-elazar-hisma» w (e+f)) (k : allowed «rabbi-elazar-hisma» w e) : f>w-e ∧ e+f>w := by
  unfold allowed at *
  grind

end Talmud.LaborerCap

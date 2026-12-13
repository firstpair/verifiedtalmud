import VerifiedTalmud.Catalog

namespace Talmud.DawnRenewal
open Catalog
set_option autoImplicit false

def dawn (p : Person) (c f n : Prop) := p=«rabbi-elazar-b-shimon» ∧ ((c → ¬n) ∧ (f → n))

theorem inference (c f n : Prop) (x : dawn «rabbi-elazar-b-shimon» c f n) (h : n) : ¬c ∧ ¬dawn «rabbi-elazar-b-shimon» True f True := by
  unfold dawn at *
  grind

theorem compatibility (c f : Prop) : (dawn «rabbi-elazar-b-shimon» c f True ∨ dawn «rabbi-elazar-b-shimon» c f False) ↔ ¬(c ∧ f) := by
  unfold dawn at *
  grind

end Talmud.DawnRenewal

import VerifiedTalmud.Catalog

namespace Talmud.OxFundCap
open Catalog
set_option autoImplicit false

def payment (p : Person) (h v f s : Nat) := p=«rabbi-elazar-b-pedat» ∧ (f=2*h ∧ s=min h v)

theorem strict (h v f s : Nat) (x : payment «rabbi-elazar-b-pedat» h v f s) (a : 0<h) : s<f ∧ f-s≥h := by
  unfold payment at *
  grind

theorem binding (h v f s : Nat) (x : payment «rabbi-elazar-b-pedat» h v f s) : (h<f-s ↔ v<h) ∧ (v<h → s=v) := by
  unfold payment at *
  grind

end Talmud.OxFundCap

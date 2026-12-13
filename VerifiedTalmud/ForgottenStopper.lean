import VerifiedTalmud.Catalog

namespace Talmud.ForgottenStopper
open Catalog
set_option autoImplicit false

def stopper (p : Person) (d f b : Prop) := p=«rav-chiya-b-ashi» ∧ ((d → b) ∧ (f → ¬d))

theorem challenge (d f b : Prop) (x : stopper «rav-chiya-b-ashi» d f b) (h : ¬b) (q : d ∨ f) : ¬d ∧ f := by
  unfold stopper at *
  grind

theorem compatibility (d f : Prop) : (stopper «rav-chiya-b-ashi» d f False ∧ stopper «rav-chiya-b-ashi» d f True) ↔ ¬d := by
  unfold stopper at *
  grind

end Talmud.ForgottenStopper

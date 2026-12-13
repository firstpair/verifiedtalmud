import VerifiedTalmud.Catalog

namespace Talmud.EggPortion
open Catalog
set_option autoImplicit false

def portion (p : Person) (f e q : Nat) := p=«rav-nachman-b-yaakov» ∧ (0<f ∧ f≤e ∧ f≤q)

theorem short (f e q : Nat) (h : portion «rav-nachman-b-yaakov» f e q) (k : q<e) : 0<e-f ∧ e-q≤e-f := by
  unfold portion at *
  grind

theorem gap (f e q : Nat) (a : 0<f) (x : f≤e) : (portion «rav-nachman-b-yaakov» f e q ∧ q<e) ↔ f≤q ∧ q-f<e-f := by
  unfold portion at *
  grind

end Talmud.EggPortion

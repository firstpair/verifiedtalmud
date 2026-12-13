import VerifiedTalmud.Catalog

namespace Talmud.DifficultRescue
open Catalog
set_option autoImplicit false

def share (p : Person) (a : Prop) (t v : Nat) := p=«rav-ashi» ∧ ((a ∧ v=t) ∨ (¬a ∧ v+v=t))

theorem difference (t v : Nat) (x : share «rav-ashi» False t v) : (share «rav-ashi» True t v ↔ t=0) := by
  unfold share at *
  grind

theorem gain (t u v : Nat) (x : share «rav-ashi» False t u) (y : share «rav-ashi» True t v) : v-u=u ∧ v=2*u := by
  unfold share at *
  grind

end Talmud.DifficultRescue

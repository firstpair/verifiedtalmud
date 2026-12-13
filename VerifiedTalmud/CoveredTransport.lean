import VerifiedTalmud.Catalog

namespace Talmud.CoveredTransport
open Catalog
set_option autoImplicit false

def permission (p : Person) (d w c : Prop) := p=«rav-ashi» ∧ ((c ↔ d ∧ w))

theorem cover (d w c : Prop) (x : permission «rav-ashi» d w c) : (w ∧ ¬c ↔ w ∧ ¬d) ∧ (c → d) := by
  unfold permission at *
  grind

theorem contrast (d w c : Prop) (x : permission «rav-ashi» d w c) : (permission «rav-ashi» (¬d) w c ↔ ¬w) := by
  unfold permission at *
  grind

end Talmud.CoveredTransport

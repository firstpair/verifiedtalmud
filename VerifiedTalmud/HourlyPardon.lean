import VerifiedTalmud.Catalog

namespace Talmud.HourlyPardon
open Catalog
set_option autoImplicit false

def atonement (p : Person) (t e : Nat) (z h : Prop) := p=«rav-zera» ∧ (0<e ∧ (z ↔ 0<t) ∧ (h ↔ e≤t))

theorem gap (t e : Nat) (z h : Prop) (x : atonement «rav-zera» t e z h) : (z ∧ ¬h ↔ 0<t ∧ t<e) ∧ (h → z) := by
  unfold atonement at *
  grind

theorem coincidence (t e : Nat) (z h : Prop) (x : atonement «rav-zera» t e z h) : ((z ↔ h) ↔ t=0 ∨ e≤t) := by
  unfold atonement at *
  grind

end Talmud.HourlyPardon

import VerifiedTalmud.Catalog

namespace Talmud.EncumberedDowry
open Catalog
set_option autoImplicit false

def recover (p : Person) (d s : Prop) := p=«rabi» ∧ ((s ↔ d))

theorem stable (d s r : Prop) (h : recover «rabi» d s) (k : recover «rabi» d r) : s ↔ r := by
  unfold recover at *
  grind

theorem identify (d e s r : Prop) (h : recover «rabi» d s) (k : recover «rabi» e r) (x : s) (y : ¬r) : d ∧ ¬e := by
  unfold recover at *
  grind

end Talmud.EncumberedDowry

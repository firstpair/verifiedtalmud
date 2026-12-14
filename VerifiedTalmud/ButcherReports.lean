import VerifiedTalmud.Catalog

namespace Talmud.ButcherReports
open Catalog
set_option autoImplicit false

def reading (p : Person) (r e c : Prop) := p=«rabi» ∧ ((c ↔ r ∧ e))

theorem discriminator (e a b : Prop) (x : reading «rabi» False e a) (y : reading «rabi» True e b) : (¬(a ↔ b) ↔ e) ∧ ¬a := by
  unfold reading at *
  grind

theorem diagnosis (r e : Prop) (x : reading «rabi» r e False) : (e → ¬r) ∧ (r → ¬e) ∧ reading «rabi» False False False := by
  unfold reading at *
  grind

end Talmud.ButcherReports

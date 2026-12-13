import VerifiedTalmud.Catalog

namespace Talmud.DeedConsent
open Catalog
set_option autoImplicit false

def consent (p : Person) (m f d : Prop) := p=«rav-nachman-b-yaakov» ∧ ((m ∧ d) ∨ (¬m ∧ f))

theorem contrast (f d : Prop) : consent «rav-nachman-b-yaakov» True f d ∧ ¬consent «rav-nachman-b-yaakov» False f d ↔ d ∧ ¬f := by
  unfold consent at *
  grind

theorem invariant (f d : Prop) : (consent «rav-nachman-b-yaakov» True f d ↔ consent «rav-nachman-b-yaakov» False f d) ↔ (f ↔ d) := by
  unfold consent at *
  grind

end Talmud.DeedConsent

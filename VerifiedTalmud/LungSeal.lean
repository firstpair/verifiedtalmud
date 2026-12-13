import VerifiedTalmud.Catalog

namespace Talmud.LungSeal
open Catalog
set_option autoImplicit false

def sealing (p : Person) (s a c : Prop) := p=«rav-nachman-b-yaakov» ∧ ((c → s) ∧ (c → a))

theorem restriction (s a c : Prop) (h : sealing «rav-nachman-b-yaakov» s a c) (_x : s) : (¬a → ¬c) ∧ sealing «rav-nachman-b-yaakov» s True c := by
  unfold sealing at *
  grind

theorem difference (s a : Prop) : (sealing «rav-nachman-b-yaakov» s a True ↔ s) ↔ (s → a) := by
  unfold sealing at *
  grind

end Talmud.LungSeal

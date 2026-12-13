import VerifiedTalmud.Catalog

namespace Talmud.MuktzehAgreement
open Catalog
set_option autoImplicit false

def link (p : Person) (m n : Prop) := p=«rav-nachman-b-yaakov» ∧ ((m → n) ∧ (¬m → ¬n))

theorem diagnose (m n : Prop) (h : link «rav-nachman-b-yaakov» m n) : (n → m) ∧ (¬n → ¬m) := by
  unfold link at *
  grind

theorem divergence (m n a b : Prop) (h : link «rav-nachman-b-yaakov» m n) (k : link «rav-nachman-b-yaakov» a b) : (m ↔ a) ↔ (n ↔ b) := by
  unfold link at *
  grind

end Talmud.MuktzehAgreement

import VerifiedTalmud.Catalog

namespace Talmud.CreditorSlip
open Catalog
set_option autoImplicit false

def receipt (p : Person) (t v a : Prop) := p=«rav» ∧ ((v ↔ t) ∧ (a → ¬t))

theorem advance (t v a : Prop) (h : receipt «rav» t v a) (x : a) : ¬v ∧ ¬t := by
  unfold receipt at *
  grind

theorem torn (t v a : Prop) (h : receipt «rav» t v a) (x : v) : t ∧ ¬a := by
  unfold receipt at *
  grind

end Talmud.CreditorSlip

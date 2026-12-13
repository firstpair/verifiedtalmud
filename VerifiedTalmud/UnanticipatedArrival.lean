import VerifiedTalmud.Catalog

namespace Talmud.UnanticipatedArrival
open Catalog
set_option autoImplicit false

def compatible (p : Person) (a c t : Prop) := p=«rav-zera» ∧ ((a → ¬c) ∧ (a → t))

theorem pair (c t : Prop) : compatible «rav-zera» True c t ↔ ¬c ∧ t := by
  unfold compatible at *
  grind

theorem insufficient (c t : Prop) (h : compatible «rav-zera» True c t) : t ∧ compatible «rav-zera» False c t ∧ ¬ compatible «rav-zera» True True t := by
  unfold compatible at *
  grind

end Talmud.UnanticipatedArrival

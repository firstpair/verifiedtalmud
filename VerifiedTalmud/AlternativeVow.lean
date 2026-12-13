import VerifiedTalmud.Catalog

namespace Talmud.AlternativeVow
open Catalog
set_option autoImplicit false

def ambiguity (p : Person) (q d h : Prop) := p=«rabbi-meir» ∧ ((q → d ∧ h))

theorem absence (q d h : Prop) (x : ambiguity «rabbi-meir» q d h) (u : ¬d ∨ ¬h) : ¬q := by
  unfold ambiguity at *
  grind

theorem nonconverse (d h : Prop) : (ambiguity «rabbi-meir» True d h ∧ ambiguity «rabbi-meir» False d h) ↔ d ∧ h := by
  unfold ambiguity at *
  grind

end Talmud.AlternativeVow

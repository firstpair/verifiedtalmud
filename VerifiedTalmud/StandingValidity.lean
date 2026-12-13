import VerifiedTalmud.Catalog

namespace Talmud.StandingValidity
open Catalog
set_option autoImplicit false

def service (p : Person) (s v l : Prop) := p=«rav-nachman-b-yaakov» ∧ ((v → s) ∧ (¬s → ¬l))

theorem sitting (s v l : Prop) (x : service «rav-nachman-b-yaakov» s v l) (y : ¬s) : ¬v ∧ ¬l := by
  unfold service at *
  grind

theorem nonproof : service «rav-nachman-b-yaakov» False False False ∧ ¬service «rav-nachman-b-yaakov» False False True := by
  unfold service at *
  grind

end Talmud.StandingValidity

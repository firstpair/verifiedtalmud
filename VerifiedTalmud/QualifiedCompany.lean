import VerifiedTalmud.Catalog

namespace Talmud.QualifiedCompany
open Catalog
set_option autoImplicit false

def exceptional (p : Person) (j f d : Prop) := p=«rav» ∧ ((j → f) ∧ (f → d))

theorem scope (j f d : Prop) (a : exceptional «rav» j f d) (h : ¬d) : ¬j ∧ ¬f := by
  unfold exceptional at *
  grind

theorem presumption : exceptional «rav» False False False ∧ exceptional «rav» False True True := by
  unfold exceptional at *
  grind

end Talmud.QualifiedCompany

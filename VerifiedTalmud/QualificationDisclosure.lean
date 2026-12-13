import VerifiedTalmud.Catalog

namespace Talmud.QualificationDisclosure
open Catalog
set_option autoImplicit false

def advice (p : Person) (q f d : Prop) := p=«rabbi-ammi» ∧ (q ∧ (¬f → d))

theorem warning (q f : Prop) : (advice «rabbi-ammi» q f True ∧ ¬advice «rabbi-ammi» q f False) ↔ q ∧ ¬f := by
  unfold advice at *
  grind

theorem independent (f : Prop) : advice «rabbi-ammi» True f True ∧ ¬ advice «rabbi-ammi» False f True := by
  unfold advice at *
  grind

end Talmud.QualificationDisclosure

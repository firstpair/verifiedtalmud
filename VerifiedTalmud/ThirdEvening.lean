import VerifiedTalmud.Catalog

namespace Talmud.ThirdEvening
open Catalog
set_option autoImplicit false

def reading (p : Person) (e t b : Prop) := p=«abaye» ∧ ((e ↔ t) ∧ ¬b)

theorem possible : reading «abaye» True True False ∧ reading «abaye» False False False := by
  unfold reading at *
  grind

theorem nonproof (e t b : Prop) (x : reading «abaye» e t b) (h : e) : t ∧ ¬(e → b) := by
  unfold reading at *
  grind

end Talmud.ThirdEvening

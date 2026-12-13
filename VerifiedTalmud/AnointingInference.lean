import VerifiedTalmud.Catalog

namespace Talmud.AnointingInference
open Catalog
set_option autoImplicit false

def text (p : Person) (a d : Prop) := p=«rebbi-abba-mari» ∧ (¬a → ¬d)

theorem reading (a d : Prop) (h : text «rebbi-abba-mari» a d) (x : d) : a ∧ ¬text «rebbi-abba-mari» False d := by
  unfold text at *
  grind

theorem deletion (d : Prop) : (text «rebbi-abba-mari» True d ∧ ¬text «rebbi-abba-mari» False d) ↔ d := by
  unfold text at *
  grind

end Talmud.AnointingInference

import VerifiedTalmud.Catalog

namespace Talmud.SilentPremise
open Catalog
set_option autoImplicit false

def argument (p : Person) (s m c : Prop) := p=«rebbi-abba-mari» ∧ ((s → m) ∧ (m → c))

theorem objection (s m c : Prop) (h : argument «rebbi-abba-mari» s m c) (x : ¬c) : ¬s ∧ ¬m := by
  unfold argument at *
  grind

theorem openCases : argument «rebbi-abba-mari» False False False ∧ argument «rebbi-abba-mari» False True True := by
  unfold argument at *
  grind

end Talmud.SilentPremise

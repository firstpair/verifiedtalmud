import VerifiedTalmud.Catalog

namespace Talmud.DoubtResponses
open Catalog
set_option autoImplicit false

def answers (p : Person) (c d t a : Prop) := p=«rabbi-oshaya» ∧ ((c → ¬t) ∧ (d → a))

theorem cannotRefute (c d t a : Prop) (x : answers «rabbi-oshaya» c d t a) (y : c ∨ d) : ¬(t ∧ ¬a) := by
  unfold answers at *
  grind

theorem independent : answers «rabbi-oshaya» True False False False ∧ answers «rabbi-oshaya» False True True True ∧ ¬answers «rabbi-oshaya» True True True False := by
  unfold answers at *
  grind

end Talmud.DoubtResponses
